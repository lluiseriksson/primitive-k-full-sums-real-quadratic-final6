import RealKFull.Ring
import RealKFull.Trees
namespace RealKFull
set_option maxHeartbeats 60000000

def near (a b : Int) := max 0 (max a (-b))
def far (a b : Int) := max (-a) b

def fits (d t a b n : Int) (z : Z) : Bool :=
  let v := b-n*z.2
  let u := 2*(a-n*z.1)+t*v
  decide (far u (u+2+t)^2 - d*near v (v+1)^2 < 4*n^2 ∧
          d*far v (v+1)^2 - near u (u+2+t)^2 < 4*n^2)

def cover (d t a b n : Int) : SquareTree → Bool
  | .leaf i j => fits d t a b n (i,j)
  | .node ll lh hl hh =>
    cover d t (2*a) (2*b) (2*n) ll &&
    cover d t (2*a) (2*b+1) (2*n) lh &&
    cover d t (2*a+1) (2*b) (2*n) hl &&
    cover d t (2*a+1) (2*b+1) (2*n) hh

theorem euclideanCover :
    entries.all (fun e => cover e.D (e.D%2:Nat) 0 0 1 (tree e.D)) = true := by decide +kernel

theorem squareTrap (l r x h : Int) (hh : 0 < h) (hl : l*h ≤ x) (hr : x ≤ r*h) :
    (near l r)^2*h^2 ≤ x^2 ∧ x^2 ≤ (far l r)^2*h^2 := by
  have mm (a b : Int) : max a b*h = max (a*h) (b*h) := by
    rcases Int.le_total a b with w|w
    · rw [Int.max_eq_right w, Int.max_eq_right (Int.mul_le_mul_of_nonneg_right w (by omega))]
    · rw [Int.max_eq_left w, Int.max_eq_left (Int.mul_le_mul_of_nonneg_right w (by omega))]
  let ax := max x (-x)
  have lo : near l r*h ≤ ax := by
    unfold near
    dsimp [ax]
    rw [mm,mm]
    simp only [Int.zero_mul,Int.neg_mul]
    omega
  have hi : ax ≤ far l r*h := by
    unfold far
    dsimp [ax]
    rw [mm, Int.neg_mul]
    omega
  have e : ax^2 = x^2 := by
    dsimp [ax]
    cases Int.le_total x (-x) with
    | inl he => rw [Int.max_eq_right he, Int.pow_succ, Int.pow_one, Int.neg_mul_neg,
        Int.pow_succ, Int.pow_one]
    | inr he => rw [Int.max_eq_left he]
  have z : 0 ≤ near l r*h := Int.mul_nonneg (by unfold near; omega) (by omega)
  have q (m n : Int) (hm : 0 ≤ m) (hmn : m ≤ n) : m^2 ≤ n^2 := by
    have u := Int.mul_le_mul_of_nonneg_left hmn hm
    have v := Int.mul_le_mul_of_nonneg_right hmn (Int.le_trans hm hmn)
    rw [Int.pow_succ, Int.pow_one, Int.pow_succ n, Int.pow_one]
    exact Int.le_trans u v
  have s := q _ _ z lo
  have w := q _ _ (Int.le_trans z lo) hi
  rw [e] at s w
  rw [← Int.mul_pow, ← Int.mul_pow]
  exact ⟨s,w⟩

def remainderForm (d t x y h : Int) (z : Z) :=
  (2*(x-z.1*h)+t*(y-z.2*h))^2 - d*(y-z.2*h)^2

theorem fits_sound (d t a b n x y h : Int) (z : Z)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : 0 < n) (hh : 0 < h)
    (ha : a*h ≤ n*x ∧ n*x ≤ (a+1)*h) (hb : b*h ≤ n*y ∧ n*y ≤ (b+1)*h)
    (ok : fits d t a b n z = true) :
    -(4*h^2) < remainderForm d t x y h z ∧ remainderForm d t x y h z < 4*h^2 := by
  let v := b-n*z.2
  let u := 2*(a-n*z.1)+t*v
  let Y := n*(y-z.2*h)
  let X := n*(2*(x-z.1*h)+t*(y-z.2*h))
  have shift (a x z : Int) (bounds : a*h ≤ n*x ∧ n*x ≤ (a+1)*h) :
      (a-n*z)*h ≤ n*(x-z*h) ∧ n*(x-z*h) ≤ (a-n*z+1)*h := by
    simp only [Int.add_mul, Int.one_mul, Int.sub_mul, Int.mul_sub, Int.mul_assoc] at bounds ⊢
    omega
  obtain ⟨vl,vr⟩ : v*h ≤ Y ∧ Y ≤ (v+1)*h := shift b y z.2 hb
  obtain ⟨al,ar⟩ := shift a x z.1 ha
  have scale : X = 2*(n*(x-z.1*h)) + t*Y := by
    unfold X Y
    rw [Int.mul_add, Int.mul_left_comm n 2, Int.mul_left_comm n t]
  have ul : u*h ≤ X := by
    unfold u
    rw [scale, Int.add_mul, Int.mul_assoc, Int.mul_assoc t]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left al (by decide))
      (Int.mul_le_mul_of_nonneg_left vl ht)
  have ur : X ≤ (u+2+t)*h := by
    have bound := Int.add_le_add (Int.mul_le_mul_of_nonneg_left ar (show (0:Int) ≤ 2 by decide))
      (Int.mul_le_mul_of_nonneg_left vr ht)
    rw [scale]
    unfold u
    simp only [Int.add_mul, Int.mul_assoc, Int.one_mul, Int.mul_add] at bound ⊢
    omega
  obtain ⟨lx,rx⟩ := squareTrap _ _ X h hh ul ur
  obtain ⟨ly,ry⟩ := squareTrap _ _ Y h hh vl vr
  have dy := Int.mul_le_mul_of_nonneg_left ly hd
  have ey := Int.mul_le_mul_of_nonneg_left ry hd
  have hp (a : Int) (h : 0 < a) : 0 < a^2 := by
    rw [Int.pow_succ,Int.pow_one]; exact Int.mul_pos h h
  have ok' : far u (u+2+t)^2 - d*near v (v+1)^2 < 4*n^2 ∧
          d*far v (v+1)^2 - near u (u+2+t)^2 < 4*n^2 := of_decide_eq_true ok
  have f := Int.mul_lt_mul_of_pos_right ok'.1 (hp h hh)
  have g := Int.mul_lt_mul_of_pos_right ok'.2 (hp h hh)
  have e : X^2-d*Y^2 = n^2*remainderForm d t x y h z := by
    unfold X Y remainderForm
    rw [Int.mul_pow, Int.mul_pow, Int.mul_sub (n^2), Int.mul_left_comm d]
  simp only [Int.sub_mul, Int.mul_assoc] at f g
  constructor
  · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (hp n hn))
    rw [← e, Int.mul_neg, Int.mul_left_comm _ 4]
    omega
  · apply Int.lt_of_mul_lt_mul_left _ (Int.le_of_lt (hp n hn))
    rw [← e, Int.mul_left_comm _ 4]
    omega

theorem cover_sound (d t x y h : Int)
    (hd : 0 ≤ d) (ht : 0 ≤ t) (hh : 0 < h)
    (cert : SquareTree) (a b n : Int) (hn : 0 < n)
    (ha : a*h ≤ n*x ∧ n*x ≤ (a+1)*h) (hb : b*h ≤ n*y ∧ n*y ≤ (b+1)*h)
    (ok : cover d t a b n cert = true) :
    ∃ z : Z, -(4*h^2) < remainderForm d t x y h z ∧
      remainderForm d t x y h z < 4*h^2 := by
  induction cert generalizing a b n with
  | leaf i j =>
    exact ⟨(i,j),fits_sound _ _ _ _ _ _ _ _ (i,j) hd ht hn hh ha hb ok⟩
  | node _ _ _ _ ll lh hl rh =>
    simp only [cover,Bool.and_eq_true] at ok
    obtain ⟨⟨⟨f,g⟩,j⟩,k⟩ := ok
    have halves (a x : Int) (bounds : a*h ≤ n*x ∧ n*x ≤ (a+1)*h) :
        (2*a*h ≤ 2*n*x ∧ 2*n*x ≤ (2*a+1)*h) ∨
        ((2*a+1)*h ≤ 2*n*x ∧ 2*n*x ≤ (2*a+1+1)*h) := by
      simp only [Int.add_mul, Int.one_mul, Int.mul_assoc] at bounds ⊢
      omega
    have hn' : 0 < 2*n := by omega
    rcases halves a x ha with xlo|xhi <;> rcases halves b y hb with ylo|yhi
    · exact ll _ _ _ hn' xlo ylo f
    · exact lh _ _ _ hn' xlo yhi g
    · exact hl _ _ _ hn' xhi ylo j
    · exact rh _ _ _ hn' xhi yhi k

theorem euclidean (e : Entry) (he : e ∈ entries) (x y h : Int)
    (hh : 0 < h) (hx : 0 ≤ x ∧ x ≤ h) (hy : 0 ≤ y ∧ y ≤ h) :
    ∃ z : Z, -(h^2) < N e.D (x-z.1*h,y-z.2*h) ∧
      N e.D (x-z.1*h,y-z.2*h) < h^2 := by
  have ht := List.all_eq_true.mp euclideanCover e he
  obtain ⟨z,hl,hr⟩ := cover_sound e.D (e.D%2:Nat) x y h
    (by omega) (by omega) hh (tree e.D) 0 0 1 (by decide) (by simpa) (by simpa) ht
  refine ⟨z,?_⟩
  have disc : (e.D : Int) = ((e.D%2:Nat):Int)*((e.D%2:Nat):Int) + 4*((e.D/4:Nat):Int) := by
    simp [entries] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have norm (a b t c : Int) :
      (2*a+t*b)^2 - (t*t+4*c)*b^2 = 4*binaryNorm t c a b := by
    rw [Int.pow_succ, Int.pow_one, Int.pow_succ b, Int.pow_one]
    rw [show (4:Int) = 2*2 by decide, Int.mul_assoc 2 2, Int.mul_assoc 2 2]
    simp only [binaryNorm, Int.two_mul]
    simp only [Int.mul_add, Int.mul_comm, Int.mul_left_comm]
    omega
  unfold remainderForm at hl hr
  rw [disc, norm] at hl hr
  simp only [N, Int.natCast_emod, Int.cast_ofNat_Int] at hl hr ⊢
  omega

end RealKFull
