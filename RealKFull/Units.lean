import RealKFull.Ring
namespace RealKFull
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

/-- Prove the bounds on powers of a possible residual prime by bisection. -/
def between (n j : Nat) : Nat → Nat → Nat → Bool
  | 0, l, u => l^j < n && n < u^j && u == l+1
  | fuel+1, l, u =>
    if u == l+1 then l^j < n && n < u^j
    else
      let m := (l+u)/2
      if m^j < n then between n j fuel m u else between n j fuel l m

def gapTest (n : Nat) : Bool :=
  [5,6,7,8,9].all fun j => between n j 33 0 (2^32)

def strip (p : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel+1, n => if n%p == 0 then strip p fuel (n/p) else n

/-- Exhaustion returns false so a fuel limit cannot justify rejection. -/
def trial : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | fuel+1, p, n =>
    if p^10 > n then gapTest n
    else if n%p != 0 then trial fuel (p+1) n
    else if n%(p^5) != 0 then true
    else trial fuel (p+1) (strip p 160 n)

def splitOff (n : Nat) : Bool :=
  let f := 45848063
  n%f == 0 && Nat.gcd (n/f) f == 1 && trial 100 2 f

def reject (n : Nat) : Bool := n == 0 || splitOff n || trial 5000 2 n

/-- Both signs of 1 plus a power, via trace and signed norm. -/
def sieve (t δ : Int) : Nat → Int → Int → Int → Nat → List (Nat × Bool × Nat)
  | 0, _, _, _, _ => []
  | r+1, a, b, u, i =>
    let plus := (1+u+a).natAbs
    let minus := (1+u-a).natAbs
    let tail := sieve t δ r b (t*b-δ*a) (δ*u) (i+1)
    let rest := if reject minus then tail else (i,false,minus)::tail
    if reject plus then rest else (i,true,plus)::rest

def candidates (t δ : Int) (n : Nat) := sieve t δ n 2 t 1 0

def tr (D : Nat) (x : Z) := 2*x.1 + ((D%2:Nat):Int)*x.2

theorem traceStep (D : Nat) (x y : Z) :
    tr D (mul D x (mul D x y)) = tr D x * tr D (mul D x y) - N D x * tr D y := by
  simp only [tr, mul, N, binaryNorm, Int.two_mul, Int.natCast_emod, Int.cast_ofNat_Int]
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

theorem normStep (D : Nat) (x y : Z) :
    N D (mul D x y) = N D x * N D y := by
  unfold N mul
  rw [← productNorm]
  simp only [Int.natCast_emod, Int.cast_ofNat_Int, Int.mul_add,
    Int.add_assoc, Int.mul_comm, Int.mul_left_comm]

theorem signedNorms (D : Nat) (x : Z) :
    N D (add (1,0) x) = 1 + N D x + tr D x ∧
    N D (add (1,0) (neg x)) = 1 + N D x - tr D x := by
  simp only [N, binaryNorm, tr, add, neg, Int.zero_add, Int.two_mul,
    Int.natCast_emod, Int.cast_ofNat_Int]
  simp only [Int.mul_add, Int.add_mul, Int.mul_one, Int.one_mul, Int.mul_neg, Int.neg_mul,
    Int.neg_neg, Int.mul_comm, Int.mul_left_comm]
  omega

def direct (D : Nat) (x : Z) : Nat → Nat → List (Nat × Bool × Nat)
  | 0, _ => []
  | k+1, j =>
    let y := power D x j
    let plus := (N D (add (1,0) y)).natAbs
    let minus := (N D (add (1,0) (neg y))).natAbs
    let tail := direct D x k (j+1)
    let rest := if reject minus then tail else (j,false,minus)::tail
    if reject plus then rest else (j,true,plus)::rest

theorem sieve_direct (D : Nat) (x : Z) (k j : Nat) :
    sieve (tr D x) (N D x) k (tr D (power D x j)) (tr D (power D x (j+1)))
      (N D (power D x j)) j = direct D x k j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have recStep : tr D (power D x (j+1+1)) =
        tr D x * tr D (power D x (j+1)) - N D x * tr D (power D x j) := by
      simp only [power,traceStep]
    have normRec : N D (power D x (j+1)) = N D x * N D (power D x j) := by
      rw [power,normStep]
    obtain ⟨hp,hm⟩ := signedNorms D (power D x j)
    simp only [sieve,direct,hp,hm,← recStep,← normRec,ih]

theorem candidates_direct (D : Nat) (x : Z) (k : Nat) :
    candidates (tr D x) (N D x) k = direct D x k 0 := by
  rw [← sieve_direct]
  have h : power D x 1 = x := by simp [power,mul]
  rw [h]
  simp [candidates,power,N,binaryNorm,tr]

def survivors (x : Entry) :=
  let e := unit x.D
  candidates (2*e.1 + ((x.D%2:Nat):Int)*e.2) (N x.D e) x.limit

theorem unitSieve : entries.map (fun x => (x.D, survivors x)) =
    [(37,[]),(41,[(1,true,64),(1,false,64),(2,false,4096)]),
     (44,[]),(57,[]),(73,[]),(76,[])] :=
  by decide +kernel

end RealKFull
