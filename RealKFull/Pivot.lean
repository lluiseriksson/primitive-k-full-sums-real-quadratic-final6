import RealKFull.Caps
namespace RealKFull

theorem increment : 4*slope < 31262342+14878602 := by decide
theorem starts :
    4*(5*slope-debt 5) ≤ 149420226+69156625 ∧
    4*(6*slope-debt 6) ≤ 181849129+84921635 ∧
    4*(7*slope-debt 7) ≤ 213938527+100428661 ∧
    4*(8*slope-debt 8) ≤ 245818291+115776409 := by decide

theorem propagate {g k m : Nat} (hm : k ≤ m)
    (hg : slope*m ≤ g + debt k) : (slope*k-debt k)*m ≤ g*k := by
  have a := Nat.mul_le_mul_right k hg
  rw [Nat.add_mul, Nat.mul_right_comm] at a
  rw [Nat.sub_mul]
  have b := Nat.mul_le_mul_left (debt k) hm
  omega

theorem debt_antitone {k l : Nat} (hk : k ≥ 5) (hl : k ≤ l) :
    0 < debt l ∧ debt l ≤ debt k ∧ debt k ≤ 3030790 := by
  unfold debt
  split <;> split <;> repeat first | omega | split

theorem word121 {n u s : Nat} (hu : s ≤ u) (hn : n ≤ u) :
    3*(s : Int) - 2*u ≤ min (s : Int) (2*s-2*n) + min (s : Int) (2*n) := by
  omega

theorem word22 {s n : Nat} :
    min (0 : Int) (2*s-3*n) ≤ -(2*(n : Int)) + s + min (2*(n : Int)-s) (s-n) := by
  omega

def dyadic (l : Nat) (close : Bool) :=
  18*l - (if close then 116 else 108)

theorem closeCosts : dyadic 8 true = 28 ∧
    dyadic 15 true = 154 ∧ dyadic 16 false = 180 := by decide

theorem ternaryCosts :
    5*46*4*slope + 10*10^8 < 20*10^8 + 23*10^8 + 46*(99465213+61121364) ∧
    10*46*slope + 28*10^8 < 56*10^8+23*10^8+46*12001123 ∧
    20*46*slope < 10*10^8+23*10^8+46*(99465213+61121364) ∧
    10*23*slope < 14*10^8+23*(50000000+12001123) := by decide

theorem oddCosts :
    6*46*slope < 9*10^8+23*(82082528+35414709) ∧
    8*46*slope + 6*10^8 < 36*10^8+46*(44200000+12001123) := by decide

theorem dyadicTwelve :
    5*368*slope < (28+92)*10^8+92*(82082528+35414709) ∧
    15*368*slope+6*dyadic 12 false*10^8 < (6*154+368)*10^8 ∧
    6*368*slope+(dyadic 12 false+72)*10^8 < (2*154+184)*10^8 := by decide

theorem dyadicSix :
    2*(slope+3030790-2517312) < (yCost*100000) ∧ 2*(slope+2517312-2153207) < (yCost*100000) ∧
    2*(slope+2153207-1881325) < (yCost*100000) ∧ 2*slope < (yCost*100000) ∧
    dyadic 8 false*1000 < 368*yCost ∧
    92*(14*slope-64500000) < 90*10^8 ∧
    92*(12*slope-44200000-12001123) < 90*10^8 := by decide +kernel

/-- Rational form of the simultaneous selection at different leaders. -/
theorem selectionStep (x y z : Nat)
    (hx : x ≤ z) (hy : y ≤ z)
    (h1 : 1000000*x < 381966*z) (h2 : 1000000*y < 381966*z) :
    381966*z*z < 1000000*(z-x)*(z-y) := by
  have a : 618034*z < 1000000*(z-x) := by omega
  have b : 618034*z < 1000000*(z-y) := by omega
  have c := Nat.mul_lt_mul_of_pos_right a (show 0 < 618034*z by omega)
  have f := Nat.mul_lt_mul_of_pos_left b (show 0 < 1000000*(z-x) by omega)
  have e := Nat.lt_trans c f
  rw [Nat.mul_mul_mul_comm, Nat.mul_mul_mul_comm 1000000] at e
  have p := Nat.mul_le_mul_right (z*z) (show 1000000*381966 ≤ 618034*618034 by decide)
  rw [Nat.mul_assoc 1000000 1000000] at e
  rw [Nat.mul_assoc 1000000] at p
  rw [Nat.mul_assoc,Nat.mul_assoc 1000000]
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt p e)

end RealKFull
