import RealKFull.Euclidean
import RealKFull.Pivot
import RealKFull.Units
import RealKFull.Ring
import RealKFull.Endpoints

namespace RealKFull
abbrev Triple := Z × Z × Z

def catalog (D : Nat) : List (Triple × List Nat) :=
  match D with
  | 41 => [(((-37,10),(-27,-10),(64,0)),[6,6]),
           (((-2,5),(-1,0),(3,-5)),[8,8])]
  | 57 => [(((-459,108),(-50,11),(509,-119)),[7,8,8]),
           (((-1,0),(-1,3),(2,-3)),[7,7])]
  | 76 => [(((-32,-13),(-32,13),(64,0)),[7,7,12])]
  | _ => []

def full (k : Nat) (orders : List Nat) : Prop := ∀ n ∈ orders, k ≤ n

theorem lowerOrder {k j : Nat} {orders : List Nat} (hle : j ≤ k)
    (h : full k orders) : full j orders := fun n hn => Nat.le_trans hle (h n hn)

def filtered (D k : Nat) := (catalog D).filter (fun a => a.2.all (fun n => decide (k ≤ n)))

theorem finiteCounts :
    entries.map (fun x => [5,6,7,8,9].map fun k => (filtered x.D k).length) =
    [[0,0,0,0,0],[2,2,1,1,0],[0,0,0,0,0],[2,2,2,0,0],[0,0,0,0,0],[1,1,1,0,0]] := by decide +kernel

theorem terminal {k : Nat} (hk : 9 ≤ k) (x : Entry) (hx : x ∈ entries) :
    filtered x.D k = [] := by
  simp [entries] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [filtered,catalog,show ¬k ≤ 6 by omega,show ¬k ≤ 7 by omega,show ¬k ≤ 8 by omega]

def heightSquared (d : Nat) (t : Triple) : Z :=
  let (x,y,z) := t
  let m := fun (a b c : Z) => larger d (ab d a) (larger d (ab d b) (ab d c))
  mul d (m x y z) (m (conj d x) (conj d y) (conj d z))

def inside (d : Nat) (t : Triple) : Prop :=
  pos d (add (heightSquared d t) (-(2^(2*bits)),0)) = false

theorem catalogHeights : entries.all (fun x => (catalog x.D).all (fun r =>
    !pos x.D (add (heightSquared x.D r.1) (-(2^(2*bits)),0)))) = true :=
  by decide +kernel

/-- The two external implications are respectively the comparison in the paper
and the order-five enumeration. The search returns the list of positive orders. -/
theorem classified (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 6 ≤ k)
    (t : Triple) (orders : List Nat) (h : full k orders)
    (spectral : 1000*num x k < bits*ltwo*den k → inside x.D t)
    (search : inside x.D t → full 5 orders → (t,orders) ∈ catalog x.D) :
    (t,orders) ∈ filtered x.D k := by
  apply List.mem_filter.mpr
  exact ⟨search (spectral (coverage x hx k hk)) (lowerOrder (by omega) h),
    List.all_eq_true.mpr (fun n hn => decide_eq_true (h n hn))⟩

theorem classifiedRange (x : Entry) (hx : x ∈ entries) (k : Nat) (hk : 6 ≤ k)
    (t : Triple) (orders : List Nat) (h : full k orders)
    (spectral : 1000*num x k < bits*ltwo*den k → inside x.D t)
    (search : inside x.D t → full 5 orders → (t,orders) ∈ catalog x.D) :
    k ≤ 8 ∧ (x.D = 41 ∨ x.D = 57 ∨ x.D = 76) ∧
    (k = 8 → x.D = 41 ∧ t = ((-2,5),(-1,0),(3,-5)) ∧ orders = [8,8]) := by
  have hc := (List.mem_filter.mp (classified x hx k hk t orders h spectral search)).1
  have ub : k ≤ 8 := by
    by_cases h9 : 9 ≤ k
    · have hmem := classified x hx k hk t orders h spectral search
      rw [terminal h9 x hx] at hmem
      contradiction
    omega
  refine ⟨ub,?_⟩
  simp [entries] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [catalog] at hc ⊢
  · rcases hc with ⟨_,rfl⟩ | he
    · have := h 6 (by simp)
      omega
    · exact fun _ => he
  · rcases hc with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> have := h 7 (by simp) <;> omega
  · obtain ⟨_,rfl⟩ := hc
    have := h 7 (by simp)
    omega

def primeBases : Nat → List Z
  | 41 => [(3,1),(4,-1)]
  | 57 => [(13,4),(3,1),(4,-1)]
  | 76 => [(4,-1),(4,1),(13,3)]
  | _ => []

theorem primeNorms :
    N 41 (3,1) = 2 ∧ N 41 (4,-1) = 2 ∧
    N 57 (13,4) = -3 ∧ N 57 (3,1) = -2 ∧ N 57 (4,-1) = -2 ∧
    N 76 (4,-1) = -3 ∧ N 76 (4,1) = -3 ∧ N 76 (13,3) = -2 := by decide +kernel

/-- Return the number of exact divisions and the residual element. -/
def removeBase (d : Nat) (p : Z) : Nat → Z → Nat × Z
  | 0, x => (0,x)
  | fuel+1, x =>
    let n := N d p
    let y := mul d x (conj d p)
    if n != 0 && y.1%n == 0 && y.2%n == 0 then
      let r := removeBase d p fuel (y.1/n,y.2/n)
      (r.1+1,r.2)
    else (0,x)

def termOrders (d : Nat) (x : Z) : List Nat :=
  let r := (primeBases d).foldl (fun (state : List Nat × Z) p =>
    let w := removeBase d p 16 state.2
    (if w.1 == 0 then state.1 else state.1 ++ [w.1],w.2)) ([],x)
  if (N d r.2).natAbs == 1 then r.1 else [0]

theorem factorizations :
    termOrders 41 (28,10) = [1,5] := by decide +kernel

theorem splitExceptions :
    termOrders 41 (-26,-10) = [5,1] ∧
    termOrders 41 (64,0) = [6,6] := by decide +kernel

def rowWitness (D : Nat) (x y z a b h : Z) : Bool :=
  add (add x y) z == (0,0) && add (mul D x a) (mul D y b) == (1,0) &&
  heightSquared D (x,y,z) == h

theorem witnesses :
    rowWitness 41 (-37,10) (-27,-10) (64,0) (27,10) (0,0) (1729,640) &&
    rowWitness 41 (-2,5) (-1,0) (3,-5) (0,0) (-1,0) (254,5) &&
    rowWitness 57 (-459,108) (-50,11) (509,-119) (-1,1) (24,-5) (1174,351) &&
    rowWitness 57 (-1,0) (-1,3) (2,-3) (-1,0) (0,0) (127,3) &&
    rowWitness 76 (-32,-13) (-32,13) (64,0) (11,3) (43,10) (4235,832) :=
  by decide +kernel

def fixedByConj (d : Nat) (a : Triple × List Nat) : Bool :=
  let (x,y,z) := a.1
  [(1,0),neg (conj d (unit d))].any fun u =>
    let f := fun v => mul d u (conj d v)
    (N d u).natAbs == 1 &&
      [(y,x,z),(z,y,x),(x,z,y)].contains (f x,f y,f z)

theorem conjugateClasses : entries.all (fun e => (catalog e.D).all (fixedByConj e.D)) = true :=
  by decide +kernel

def gcdOne (d : Nat) (x y : Z) : Bool :=
  let z := mul d x (conj d y)
  Nat.gcd (Nat.gcd (N d x).natAbs (N d y).natAbs) (Nat.gcd z.1.natAbs z.2.natAbs) == 1

def rowCheck (d : Nat) (a : Triple × List Nat) : Bool :=
  let (x,y,z) := a.1
  let orders := termOrders d x ++ termOrders d y ++ termOrders d z
  add (add x y) z == (0,0) && gcdOne d x y && orders == a.2 &&
    orders.all (fun n => decide (5 ≤ n))

theorem catalogProof : entries.all (fun x => (catalog x.D).all (rowCheck x.D)) = true :=
  by decide +kernel

/-- After sorting exponents and dividing out the smallest, each successive
gap is at most one by the two real triangle inequalities. -/
def unitBox (d : Nat) (e : Z) : List (Nat × Nat × Bool × Bool) :=
  [0,1].flatMap fun i => [0,1].flatMap fun j =>
    [false,true].flatMap fun b => [false,true].filterMap fun c =>
      let y := power d e i
      let z := power d e (i+j)
      let r := add (add (1,0) (if b then y else neg y)) (if c then z else neg z)
      if r == (0,0) then some (i,j,b,c) else none

theorem unitBoxes : entries.all (fun x => (unitBox x.D (unit x.D)).isEmpty) = true :=
  by decide +kernel

theorem consecutiveBounds (n j fuel l u : Nat) (h : between n j fuel l u = true) :
    ∃ a : Nat, a^j < n ∧ n < (a+1)^j := by
  induction fuel generalizing l u with
  | zero =>
    simp only [between, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact ⟨l,h.1.1,by rw [← h.2]; exact h.1.2⟩
  | succ fuel ih =>
    rw [between] at h
    split at h
    · rename_i he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨l,h.1,by rw [← (beq_iff_eq.mp he)]; exact h.2⟩
    · dsimp only at h
      split at h <;> exact ih _ _ h

theorem gapExcludes (n j : Nat) (hj : j ∈ [5,6,7,8,9]) (h : gapTest n = true) (b : Nat) :
    b^j ≠ n := by
  obtain ⟨a,ha,hb⟩ := consecutiveBounds n j 33 0 (2^32) (List.all_eq_true.mp h j hj)
  by_cases e : b ≤ a
  · have := Nat.pow_le_pow_left e j
    omega
  · have := Nat.pow_le_pow_left (show a+1 ≤ b by omega) j
    omega
end RealKFull
