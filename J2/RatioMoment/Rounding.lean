module

public import J2.RatioMoment.Table
public import J2.RatioMoment.Translation

/-! # Integral counting of light root tests beside one selected pole -/

@[expose] public section
noncomputable section
namespace J2.RatioMoment
open Polynomial Residue MomentOrder Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R U V : Plane K} {f : K[X]} {J z : K}
    {m k i N d E F r s D c B p q a b w : ℕ}

open scoped Classical

/-- Reserve d tests at the selected pole. Round the *total* allowance
for the other poles down to an integer before testing the strict bound. -/
def room (m k E F i d : ℕ) : Bool :=
  let t := d+(E+i-F)*(m-k)/E
  decide (t = 0 ∨ F*m+t*E < i*m+E*m)

theorem rounded (hs : RationalSource P Q E F c) (he : 0 < E) (hf : E ≤ F)
    (hb : (border P).Monic) (hd : (border P).natDegree = m)
    (hz : (border P).rootMultiplicity z = k) (hk : 0 < k)
    (hc : ∀ t : K, t ≠ z → (c:ℤ)*(border P).rootMultiplicity t ≤ E)
    (hi : i+2*E < N) (hw : ∀ j < i, Quiet P Q N j)
    (hl : room m k E F i d = true)
    (ht : ∀ q v, d ≤ q → Value (center z P) (y K^q*center z Q) k N i v → v = 0) :
    Sparse P Q m N E F i := by
  let g := border P
  let μ (t : K) := if t = z then d else (E+i-F)*g.rootMultiplicity t/E
  have hmem : z ∈ g.roots.toFinset := (GD.root_mem hb.ne_zero).mpr (by rw [hz]; exact hk)
  refine ⟨μ,d+(E+i-F)*(m-k)/E,?_,of_decide_eq_true hl,?_⟩
  · rw [← Finset.add_sum_erase _ _ hmem,show μ z = d from ite_eq_left rfl]
    refine Nat.add_le_add_left (Nat.le_div_iff_mul_le he |>.mpr ?_) _
    have ha : ∑ t ∈ g.roots.toFinset.erase z, g.rootMultiplicity t = m-k := by
      have h := GD.degree_sum g
      rw [← Finset.add_sum_erase _ _ hmem] at h
      change g.natDegree = m at hd
      change g.rootMultiplicity z = k at hz
      rw [hd,hz] at h
      omega
    rw [← ha,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t h
    have htz := (Finset.mem_erase.mp h).1
    simpa only [μ,ite_eq_right htz] using Nat.div_mul_le_self ((E+i-F)*g.rootMultiplicity t) E
  intro t hh j v hj hv
  by_cases h : t = z
  · subst t
    rw [hz] at hv
    exact ht _ _ (by simpa [μ] using hj) hv
  have hp := (GD.root_mem hb.ne_zero).mp hh
  by_cases hi' : i = 0
  · subst i
    refine ratio_light (hs.centered t) hi (hc t h) ?_ hp le_rfl hv
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by omega)
      (Int.natCast_nonneg _)) (by omega)
  rw [show μ t = (E+i-F)*g.rootMultiplicity t/E from ite_eq_right h] at hj
  have hx := (Nat.div_lt_iff_lt_mul he).mp (Nat.lt_succ_of_le hj)
  apply light_test (toRatio hs) hh rfl hp (hc _ h) hi (by omega) hw _ hv
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (show (E:ℤ)+i-F ≤ ↑(E+i-F:ℕ) by omega) (Int.natCast_nonneg _)) (by exact_mod_cast hx)

end J2.RatioMoment
