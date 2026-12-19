module

public import J2.ThreeEightyFour.TripleVariation
public import J2.ThreeEightyFour.TripleColumn

/-! # The translated terminal form of a triple point and its first two rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeEightyFour.TripleColumn
open Polynomial Residue Poles TwoForty.First

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q U V E F : Plane K} {J z u v : K} {f : K[X]}

omit [IsAlgClosed K] [CharZero K] in
theorem translate_dvd (hc : x K^5 ∣ Q^3-P^4) (W : Plane K) :
    x K^5 ∣ (subst (x K) W Q)^3-(subst (x K) W P)^4 := by
  have ht := map_dvd (subst (x K) W) hc
  rwa [map_pow,subst_x,map_sub,map_pow,map_pow] at ht

omit [IsAlgClosed K] [CharZero K] in
theorem path_dvd (hc : x K^5 ∣ Q^3-P^4) (path : Shifts 3 4 3 3 P Q U V) :
    x K^5 ∣ V^3-U^4 := by
  induction path with
  | refl => exact hc
  | push _ _ _ _ _ ih => exact translate_dvd ih _

omit [IsAlgClosed K] in
theorem form_of_leading {D : K[X]} (hu : u ≠ 0) (hj : J ≠ 0)
    (ha : (border E).natDegree = 9) (hb : (border F).natDegree = 12)
    (hag : ∀ i ≤ 9, i ≠ 1 → i ≠ 5 → i ≠ 9 → (border E).coeff i = 0)
    (hbg : ∀ i ≤ 12, i ≠ 0 → i ≠ 4 → i ≠ 8 → i ≠ 12 → (border F).coeff i = 0)
    (hA : (border E).coeff 9 = u^3) (hB : (border F).coeff 12 = u^4)
    (he : localJac 3 4 E F = MvPolynomial.C (4*J))
    (hd : D.degree < 9) (hr : D.coeff 8 = v*(border E).coeff 9) (hv : border E ∣ border F-D) :
    Face E F J u v ((border E).coeff 1) := by
  have ht := congrArg border he
  rw [border_localJac,border_C] at ht
  have hl : 3*border E*derivative (border F)-4*derivative (border E)*border F =
      C (4*J) := by
    norm_num at ht ⊢
    linear_combination ht
  have p := Triple.shape hu ha hb hag hbg hA hB hl hd hr hv
  refine ⟨⟨hu,hj,p.quad,p.source⟩,?_,?_⟩
  · ext j
    simp only [first,coeff_add,term_coeff]
    by_cases h1 : j = 1
    · simp [h1]
    by_cases h5 : j = 5
    · simp [h5,p.a₅]
    by_cases h9 : j = 9
    · simp [h9,hA]
    simp only [ite_eq_right h1,ite_eq_right h5,ite_eq_right h9,add_zero]
    by_cases hj : j ≤ 9
    · exact hag j hj h1 h5 h9
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · ext j
    simp only [second,coeff_add,term_coeff]
    by_cases h0 : j = 0
    · simp [h0,p.b₀]
    by_cases h4 : j = 4
    · simp [h4,p.b₄]
    by_cases h8 : j = 8
    · simp [h8,p.b₈]
    by_cases h12 : j = 12
    · simp [h12,hB]
    simp only [ite_eq_right h0,ite_eq_right h4,ite_eq_right h8,ite_eq_right h12,add_zero]
    by_cases hj : j ≤ 12
    · exact hbg j hj h0 h4 h8 h12
    exact coeff_eq_zero_of_natDegree_lt (by omega)

open Cluster

structure Terminal (P Q U V : Plane K) (z J u v b : K) : Prop where
  path : Shifts 3 4 3 3 (center z P) (center z Q) U V
  tie : Tie U V 3 4 3 5 4
  form : Face (focus 5 4 9 U) (focus 5 4 12 V) J u v b
  flat : coeffX (focus 5 4 9 U) 1 = 0 ∧ coeffX (focus 5 4 12 V) 1 = 0

theorem terminal (h : Poles.Face 3 4 4 3 20 P Q f J) (hc : x K^5 ∣ Q^3-P^4)
    (hz : f.rootMultiplicity z = 3) (hv : Value (center z P) (center z Q) 9 40 5 v) :
    ∃ U V b, Terminal P Q U V z J (amplitude f 3 z) v b := by
  obtain ⟨g,hg,hu⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hg
  rw [amplitude_factor hg]
  obtain ⟨U,V,path,h',t⟩ := (h.chart hz (by decide)).forced
    (a := 5) (b := 4) (by decide +kernel) (by decide) rfl
  have hw := hv.shifts (by decide) path
  have hA := h'.first.column_degree t.ap t.bp t.first
  have hB := h'.second.column_degree t.ap t.bp t.second
  have he : localJac 3 4 (focus 5 4 9 U) (focus 5 4 12 V) = MvPolynomial.C (4*J) := by
    have hx := inward_source t.first t.second (path.keep (h.centered z))
    norm_num at hx
    rw [map_mul]
    exact hx
  obtain ⟨D,hd,hr,ht⟩ := hw.leading (by decide) t.ap t.bp t.first t.second
    (by decide) (by decide) hA
  have hp : Face (focus 5 4 9 U) (focus 5 4 12 V) J (g.eval z) v
      ((border (focus 5 4 9 U)).coeff 1) := by
    apply form_of_leading hu h.jn hA hB _ _ _ _ he hd hr ht
    · intro j hj h₁ h₅ h₉
      apply t.first.column_gap
      omega
    · intro j hj h₀ h₄ h₈ h₁₂
      apply t.second.column_gap
      omega
    · exact (t.first.initial_top t.bp).trans (by rw [path.border_eq.1,centered_top h.first hg])
    · exact (t.second.initial_top t.bp).trans (by rw [path.border_eq.2,centered_top h.second hg])
  exact ⟨U,V,_,path,t,hp,hp.flat t.first t.second (path_dvd (translate_dvd hc _) path) he⟩

end J2.ThreeEightyFour.TripleColumn
