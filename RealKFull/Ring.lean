import RealKFull.Caps
namespace RealKFull
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

def binaryNorm (t c a b : Int) := a*a+t*a*b-c*b*b

theorem productNorm (t c a b e f : Int) :
    binaryNorm t c (a*e+c*b*f) (a*f+b*(e+t*f)) =
      binaryNorm t c a b * binaryNorm t c e f := by
  simp only [binaryNorm, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

theorem idealMinors (t c a b e f : Int) :
    let D := a*f-b*e
    let E := a*(e+t*f)-c*b*f
    a*(a+t*b)-b*(c*b) = binaryNorm t c a b ∧
    e*(e+t*f)-f*(c*f) = binaryNorm t c e f ∧
    a*(e+t*f)-b*(c*f) = E ∧
    (c*b)*f-(a+t*b)*e = t*D-E ∧
    (c*b)*(e+t*f)-(a+t*b)*(c*f) = -c*D := by
  simp only [binaryNorm, true_and, Int.mul_neg,
    Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

theorem residueKey (t c a b e f : Int) :
    let x := a*e+c*b*f
    let y := a*f+b*(e+t*f)
    x*(e+t*f)-c*y*f = a*binaryNorm t c e f ∧
    y*e-x*f = b*binaryNorm t c e f := by
  simp only [binaryNorm, Int.mul_add, Int.mul_sub, Int.mul_comm, Int.mul_left_comm]
  omega

theorem binaryResidue (a b c : Nat) (h : (a+b+c)%2 = 0) :
    a%2=0 ∨ b%2=0 ∨ c%2=0 := by omega
theorem pageCover (i j : Nat) (hi : i < 512) (hj : j < 512) :
    ((i+j)%512+512-i)%512 = j := by omega

abbrev Z := Int × Int
def neg (x : Z) : Z := (-x.1,-x.2)
def add (x y : Z) : Z := (x.1+y.1,x.2+y.2)
def mul (D : Nat) (x y : Z) : Z :=
  (x.1*y.1+((D/4:Nat):Int)*x.2*y.2,x.1*y.2+x.2*y.1+((D%2:Nat):Int)*x.2*y.2)
def N (D : Nat) (x : Z) : Int := binaryNorm (D%2) (D/4:Nat) x.1 x.2
def conj (D : Nat) (x : Z) : Z := (x.1+((D%2:Nat):Int)*x.2,-x.2)
def pos (D : Nat) (x : Z) : Bool :=
  let a := 2*x.1+((D%2:Nat):Int)*x.2
  let b := x.2
  if b == 0 then decide (a > 0) else
  if a*b ≥ 0 then decide (b > 0) else decide (a*a > D*b*b) == decide (a > 0)
def larger (D : Nat) (x y : Z) := if pos D (add x (neg y)) then x else y
def ab (D : Nat) (x : Z) := if pos D x then x else neg x
def power (D : Nat) (x : Z) : Nat → Z
  | 0 => (1,0)
  | j+1 => mul D x (power D x j)
def capUnit (D : Nat) (e : Z) (j b : Nat) : Bool :=
  let cut : Z := (2^(2*b),0)
  pos D (add cut (neg (power D e (j-1)))) &&
  !pos D (add cut (neg (power D e j)))

def unit : Nat → Z
  | 37 => (5,2)
  | 41 => (27,10)
  | 44 => (10,3)
  | 57 => (131,40)
  | 73 => (943,250)
  | 76 => (170,39)
  | _ => (1,0)

def uscale := 10^12
def sqrtLo (d : Nat) := Nat.sqrt (d*uscale^2)
def unitArg (d r : Nat) :=
  let e := unit d
  (2*e.1.natAbs + d%2*e.2.natAbs)*uscale + e.2.natAbs*r

def ushift (d : Nat) := Nat.log2 (unitArg d (sqrtLo d) / (2*uscale))
def unitFloor (d : Nat) := lo (unitArg d (sqrtLo d)) (2*uscale) (ushift d)
def unitUp (d : Nat) := unitFloor d + 1

def unitLogCert (d : Nat) : Bool :=
  let r := sqrtLo d
  decide (0 < (unit d).1 ∧ 0 < (unit d).2 ∧ r^2 < d*uscale^2 ∧ d*uscale^2 < (r+1)^2) &&
    logCert (unitArg d r) (2*uscale) (ushift d) (unitFloor d) &&
    logCert (unitArg d (r+1)) (2*uscale) (ushift d) (unitFloor d)

theorem unitLogTable : entries.all (fun x => unitLogCert x.D) = true := by decide +kernel

def Entry.limit (x : Entry) := 2*x.binaryUp 5*ltwo / unitUp x.D + 1

theorem exponentLimits : entries.all (fun x =>
    let b := x.binaryUp 5
    let j := x.limit
    decide ((j-1)*unitUp x.D ≤ 2*b*ltwo ∧ 2*b*utwo < j*unitFloor x.D) &&
    capUnit x.D (unit x.D) j b) = true := by decide +kernel

/-- The trace of a smaller positive unit would have to be a positive
square root of D*b^2 + 4 or D*b^2 - 4. Check the two adjacent squares. -/
def traceCheck (D b t : Nat) (e : Z) : Bool :=
  let u := Nat.sqrt t
  decide (u^2 ≤ t ∧ t < (u+1)^2) &&
    (u^2 != t || (u+D%2*b)%2 != 0 ||
     !pos D (add e (neg (((u:Int)-((D%2*b:Nat):Int))/2,b))))

def box (D : Nat) (e : Z) : Bool :=
  (N D e).natAbs == 1 && pos D (add e (-2,0)) && pos D (add (2137,0) (neg e)) &&
    (List.range 356).all fun i =>
      let b := i+1
      traceCheck D b (D*b*b-4) e && traceCheck D b (D*b*b+4) e
theorem fundamental :
    entries.all (fun x => box x.D (unit x.D)) = true := by decide +kernel

theorem exceptionalNorm :
    mul 41 (64,0) (unit 41) = add (power 41 (unit 41) 2) (-1,0) ∧
    N 41 (14,5) = 16 ∧ N 41 (-13,-5) = -16 ∧
    add (1,0) (unit 41) = mul 41 (2,0) (14,5) ∧
    add (1,0) (neg (unit 41)) = mul 41 (2,0) (-13,-5) := by decide +kernel

end RealKFull
