module

public import J2.Small360.Budget
public import J2.Transfer.Infinity

/-! # Two simultaneous equality cases force a forbidden split -/

@[expose] public section
noncomputable section
namespace J2.Small360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H U V T B W G : Plane K} {z u v a b t w J : K}
    {f g p L : K[X]} {m n i j k l N : ℕ} {M : ℕ → K[X]}
    {A D : K[X]} {r s c d E F : ℕ}
open Opposite

set_option maxHeartbeats 2000000 in
theorem small (g : Branch P Q H z 120 2 3 95 20 5 1 5 4 k) (hk : k = 2 ∨ k = 3) :
    let f := GD.unitLeading (col H)
    f.rootMultiplicity 0 = 1 ∧ (∀ t, f.rootMultiplicity t ≤ 3) ∧
      ∃ t, 2 ≤ f.rootMultiplicity t := by
  obtain ⟨L,κ,hp,hz⟩ := g.positions
  have hc := g.corners hp hz
  have hm : ∀ q ∈ (Sieve.Edge.mk 95 20 5 1 5 4 k).corners 2 3,
      q.2.sum = 19 ∧ ∀ i ∈ q.2, i ≤ 3 := by
    rcases hk with rfl|rfl <;> decide +kernel
  obtain ⟨hs,ht⟩ := hm _ hc
  have hd : L.natDegree = 19 := (masses_total L).symm.trans hs
  have ho := g.column_positions hp
  rw [hd] at ho
  have h₀ : (GD.unitLeading (col H)).rootMultiplicity 0 = 1 := ho.order_zero
  refine ⟨h₀,?_,?_⟩
  · intro a
    by_cases ha : a = 0
    · rw [ha,h₀]; decide
    rw [ho.order ha,pow_one]
    by_cases hn : L.rootMultiplicity a = 0
    · omega
    exact ht _ ((masses_mem L).mpr ⟨a,(GD.root_mem ho.ne).mpr (by omega),rfl⟩)
  refine ⟨z^5,?_⟩
  rw [ho.order (pow_ne_zero _ g.root_ne),pow_one,hz]
  omega


theorem site (g : Branch P Q H z 120 2 3 95 20 5 1 5 4 k)
    (h : Horizontal P Q T 2 3 100 20) (hc : Centered P Q 2 3 100 20 95) :
    ∃ t, (row T).rootMultiplicity t = 5 ∧
      ∀ u : K, u ≠ 0 → u ≠ t → (row T).rootMultiplicity u = 0 := by
  obtain ⟨L,hL,hn⟩ := order_factor h.ne 0
  rw [h.order_zero hc] at hL
  have hne : L ≠ 0 := fun he => hn (by rw [he,eval_zero])
  have ht (t : K) (ht : t ≠ 0) : (row T).rootMultiplicity t = L.rootMultiplicity t := by
    rw [hL,rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) hne),
      rootMultiplicity_eq_zero (by simp [ht]),zero_add]
  have hd : L.natDegree = 5 := by
    have he := congrArg natDegree hL
    rw [h.degree,natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero _)) hne,natDegree_pow,
      natDegree_X_sub_C] at he
    omega
  obtain ⟨t,hw⟩ := IsAlgClosed.exists_root L (by rw [degree_eq_natDegree hne,hd];decide)
  have ht' : t ≠ 0 := by rintro rfl;exact hn hw
  obtain ⟨a,_,ha,_,he,_⟩ := h.powers
  have hv := g.step_root (h.minimal.horizontal h.left) ha he h.ne t
  rw [ht t ht'] at hv
  have h₅ : L.rootMultiplicity t = 5 := by
    have := (rootMultiplicity_pos hne).mpr hw
    have := order_le_degree L t
    omega
  refine ⟨t,(ht t ht').trans h₅,?_⟩
  intro u hu he'
  rw [ht u hu]
  have := Cover.two_orders hne he'
  omega

theorem twenty (g : Routed P Q H z 2 3 100 20 95 20 5 1 5 4 k ⟨95,5,[]⟩)
    (hk : k = 2 ∨ k = 3) : False := by
  obtain ⟨α,β,J,hα,hβ,hf⟩ := Cover.face_coordinates g.toBranch
  have hw : mixed 5 1 = dir (-1) 5 := by funext i; fin_cases i <;> simp
  let U := MvPolynomial.C α*P
  let V := MvPolynomial.C β*Q
  have h : Face 2 3 5 4 20 (left U) (right V) (GD.unitLeading (col H)) J := by
    unfold left right U V
    rw [reindex_C_mul,reindex_C_mul,← hw]
    exact hf
  obtain ⟨T,s⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨t,ht,hu⟩ := site g.toBranch s g.centered
  obtain ⟨hn,hd,ho⟩ := s.top_orders
  have hval (u : K) : (slice U 40).rootMultiplicity u = 2*(row T).rootMultiplicity u := by
    unfold U
    rw [slice_scale]
    change (C α*slice P (2*20)).rootMultiplicity u = _
    rw [rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr hα) hn),rootMultiplicity_C,zero_add,ho]
  have hx : Axes U V t := by
    refine ⟨?_,(s.minimal.horizontal s.left).bound.C_mul α,(total_bound g.degrees.left).C_mul α,
      ?_,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨v,hv,hj⟩ := g.minimal.keller
      exact ⟨α*(β*v),mul_ne_zero hα (mul_ne_zero hβ hv),
        by unfold U V;rw [jac_C_mul_left,jac_C_mul_right,hj,map_mul,map_mul]⟩
    · rw [← hw]; exact g.leading_left.bound.C_mul α
    · rw [← hw]; exact g.leading_right.bound.C_mul β
    · rw [slice_border,h.first,← show ((GD.unitLeading (col H))^2).natDegree = 40 by
        rw [natDegree_pow,h.degree],coeff_natDegree]
      exact (h.monic.pow _).leadingCoeff
    · unfold U
      rw [slice_scale]
      exact mul_ne_zero (C_ne_zero.mpr hα) hn
    · unfold U
      rw [slice_scale,natDegree_C_mul hα]
      exact hd
    · rw [hval,s.order_zero g.centered];rfl
    intro u hu' he
    rw [hval,hu u hu' he,mul_zero]
  obtain ⟨h₀,h₁,h₂⟩ := small g.toBranch hk
  obtain ⟨A,M,hr,hd,h₄,h₁₀⟩ := hx.reach (by rw [hval,ht]) h h₀ h₁ h₂
  exact light s ht hα hx.height hx.source rfl hr hd h₄ h₁₀

theorem track118 (g : Routed P Q H z 2 3 100 20 95 20 5 1 5 4 2
    ⟨95,5,[]⟩) : False := by
  exact twenty g (.inl rfl)

theorem track119 (g : Routed P Q H z 2 3 100 20 95 20 5 1 5 4 3
    ⟨95,5,[]⟩) : False := by
  exact twenty g (.inr rfl)

end J2.Small360
