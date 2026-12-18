module

public import J2.Triple364Axis.Clock
public import J2.GD.Triples.Law
public import J2.Opposite.Count
public import J2.Opposite.Masses

/-! # The two moment identities force three distinct values -/

@[expose] public section
noncomputable section
namespace J2.Triple364Axis
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] {P Q R H G U V : Plane K}
    {A B T f g F S : K[X]} {a b z u v w J : K} {m i j n k : ℕ}
variable {c t x y₁ x₁ x₂ x₃ A₀ B₀ D₀ : K} {L : K[X]}
open GD GD.Triples

variable [IsAlgClosed K]

theorem size (ho : Orbits f L 3 1) (hl : Opposite.masses L = [3,3,3]) :
    (rad f).natDegree = 10 := by
  let φ : ℕ → ℕ := fun n => if 0 < n then 1 else 0
  have hh := ho.sum φ (by decide +kernel)
  rw [ho.order_zero,← Opposite.masses_sum L,hl,Finset.sum_congr rfl (show
      ∀ z ∈ f.roots.toFinset, φ (f.rootMultiplicity z) = 1 from
        fun z hz => ite_eq_left ((root_mem ho.full_ne).mp hz))] at hh
  simpa [rad_degree,φ] using hh

omit [IsAlgClosed K] in
theorem root_clock (h : Clock 4 7 f S 1) (hf : f.Monic) (hd : f.natDegree = 28)
    (hr : (rad f).natDegree = 10) (he : ∀ w, f.IsRoot w → (X*clusters a b c).IsRoot w) :
    ∃ L : K[X], ∃ l, L.Monic ∧ L.natDegree = 6 ∧
      Clock 4 7 f (X*clusters a b c*L) l := by
  have mp : ∀ x : K, (X^3-C x).Monic := fun x => monic_X_pow_sub_C _ (by decide)
  have ha : (clusters a b c).Monic := ((mp a).mul (mp b)).mul (mp c)
  have ht : (X*clusters a b c).natDegree = 10 := by
    rw [monic_X.natDegree_mul ha,natDegree_X]
    unfold clusters
    rw [((mp a).mul (mp b)).natDegree_mul (mp c),(mp a).natDegree_mul (mp b)]
    simp
  have hh := h.normalize
  rw [show unitLeading f = f by rw [unitLeading,hf.leadingCoeff,inv_one,map_one,mul_one]] at hh
  have hs := rad_dvd hh.nz (L := unitLeading S) (fun _ hz => (hh.at_root hz).1)
  have hr' : X*clusters a b c = rad f := by
    refine eq_of_monic_of_dvd_of_natDegree_le (rad_monic f) (monic_X.mul ha) (rad_dvd hh.nz ?_)
      (ht.trans hr.symm).le
    exact he
  rw [← hr'] at hs
  obtain ⟨L,hL⟩ := hs
  have hm := (monic_X.mul ha).of_mul_monic_left
    (show (X*clusters a b c*L).Monic by rw [← hL]; exact unit_monic h.nonzero)
  rw [hL] at hh
  have hp := (monic_X.mul ha).natDegree_mul hm
  have hdeg := hh.degree (by omega) (by omega)
  exact ⟨_,_,hm,by omega,hh⟩

def tone (a b c x : K) := (3:K)^6*a^3*(a-b)^6*(a-c)^6*x^5

omit [IsAlgClosed K] in
theorem no_repeat (hr : Clock 4 7 (X*clusters a b c^3) (X*clusters a b c*L) w) (hm : L.Monic)
    (hd : L.natDegree = 6) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a ≠ b) (hac : a ≠ c) (hx : x₁ ≠ 0) (hs : x₁+x₂+x₃ = 0)
    (ht : a*x₁+b*x₂+c*x₃ = 0) : tone a b c x₁ ≠ tone b a c x₂ := by
  intro he
  have hw : (b-c)*x₂ = -((a-c)*x₁) := by linear_combination ht-c*hs
  have hh : (3:K)^6*(a-b)^6*((a-c)*x₁)^5*(a^3*(a-c)+b^3*(b-c)) = 0 := by
    rw [show tone b a c x₂ = (3:K)^6*b^3*(a-b)^6*(b-c)*((b-c)*x₂)^5 by
      unfold tone; ring,hw] at he
    unfold tone at he
    linear_combination he
  rw [clusters_cubic] at hr
  apply (different (read_clock hr hm hd) ha hb hc)
  exact (mul_eq_zero.mp hh).resolve_left (by simp [sub_ne_zero.mpr hab,sub_ne_zero.mpr hac,hx])

omit [IsAlgClosed K] in
theorem no_three (h : Clock 4 7 f S 1) (hf : f.Monic) (hd : f.natDegree = 28)
    (hr : (rad f).natDegree = 10) (he : f = X*clusters a b c^3)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hx : x₁ ≠ 0) (hy : x₂ ≠ 0) (hs : x₁+x₂+x₃ = 0)
    (ht : a*x₁+b*x₂+c*x₃ = 0)
    (h₁ : Mark J (tone a b c x₁)) (h₂ : Mark J (tone b a c x₂))
    (h₃ : Mark J (tone c a b x₃)) : False := by
  obtain ⟨L,l,hm,hl,hr⟩ := root_clock h hf hd hr (a := a) (b := b) (c := c) (by
    intro w hw
    simp only [IsRoot,he,eval_mul,eval_pow,mul_eq_zero,pow_eq_zero_iff (by decide : 3 ≠ 0)] at hw ⊢
    exact hw)
  rw [he] at hr
  have hc' : clusters a c b = clusters a b c := by unfold clusters; ring
  have hb' : clusters b c a = clusters a b c := by unfold clusters; ring
  have hw (r s t x : K) : tone r s t x = tone r t s x := by unfold tone; ring
  rcases Mark.two h₁ h₂ h₃ with h₄|h₄|h₄
  · exact no_repeat hr hm hl ha hb hc hab hac hx hs ht h₄
  · rw [← hc'] at hr
    exact no_repeat hr hm hl ha hc hb hac hab hx (x₂ := x₃) (x₃ := x₂)
      (by linear_combination hs) (by linear_combination ht) ((hw ..).symm.trans h₄)
  rw [← hb'] at hr
  exact no_repeat hr hm hl hb hc ha hbc hab.symm hy (x₂ := x₃) (x₃ := x₁)
    (by linear_combination hs) (by linear_combination ht) ((hw ..).symm.trans (h₄.trans (hw ..)))

end J2.Triple364Axis
