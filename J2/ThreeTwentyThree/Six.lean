module

public import J2.TripleTrace.End
public import J2.GD.Triple25
public import J2.Poles.Angle
public import J2.Path.Apply

/-! # The odd row on the double cover of the sixfold point of type 7 to 10 -/

@[expose] public section
noncomputable section
namespace J2.ThreeTwentyThree
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q H T : Plane K} {z : K} {u J : K} {A B R : K[X]}

open Cluster Opposite
namespace Six

omit [IsAlgClosed K] in
theorem nonzero (h : EndForm 7 10 3 10 A B u J) (hj : J ≠ 0)
    (hd : R.degree < 21) (hr : R.coeff 20 = 0) (ht : A ∣ B-R) : False := by
  obtain ⟨f,g,t⟩ := h.compress hj (by decide) (by decide) (by decide) (q := 5) rfl
  have hf : f.natDegree ≤ 2 := by have := t.small.low; omega
  have hg : g.natDegree ≤ 3 := by have := t.large.low; omega
  obtain ⟨l,hl⟩ := GD.jet_exists 3 2 (by decide : 0 < 7) t.jet.base
  have hv := t.coefficient (j := 1) (p := 1) (w := 0) (d := 1) (v := 0)
    (by decide) (by decide) (by decide) rfl rfl hd (by simpa using hr) (by simpa using ht) hl
  rw [zero_mul] at hv
  have hz := (mul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (pow_ne_zero _ t.unit))
  have h₁ := hl.first_coeff (by decide)
  have h₂ := t.jet.first_coeff (by decide)
  have h₃ := t.jet.quadratic hf 1 (by decide)
  norm_num [hz] at h₁ h₂ h₃
  have hf' : f.coeff 1 = 0 := h₁
  have hg' : g.coeff 1 = 0 := by linear_combination h₂/7 + 10*hf'/7
  have hx : g.coeff 3 = 0 := by
    rw [hf',hg'] at h₃
    linear_combination h₃/21
  have hh := t.high hf hg rfl rfl
  rw [hx,mul_zero] at hh
  exact div_ne_zero hj (by norm_num [t.unit]) hh.symm

theorem split (h : Chart P Q 7 10 8 3 6)
    (hu : u ≠ 0) (hp : (border P).coeff 42 = u^7) (hq : (border Q).coeff 60 = u^10)
    (hJ : J ≠ 0) (hj : localJac 56 80 P Q = MvPolynomial.C J*x K^133)
    (hv : Value P Q 42 240 26 0) : False := by
  have hs : live 7 10 8 3 6 0 1 6 = [⟨1,2,10,5,0,[3]⟩] := by decide +kernel
  obtain ⟨H,L,t,c,s,_,ho,hl⟩ := unique_split h h.parent_index (by decide +kernel) hs (by decide)
  have hn := s.col_ne t.bp
  obtain ⟨z,hz,ht⟩ := Cluster.realize hn ho (show 3 ∈ masses L by simp [hl])
  obtain ⟨α,β,_,_,he,hf⟩ := s.powers
  have h₁ : border (focus 1 2 42 P) = C α*(col H)^7 := by
    rw [focus,t.first.border_reindex]
    change col (front _ _ _ _) = _
    rw [he,map_mul,col_C,map_pow]
  have h₂ : border (focus 1 2 60 Q) = C β*(col H)^10 := by
    rw [focus,t.second.border_reindex]
    change col (front _ _ _ _) = _
    rw [hf,map_mul,col_C,map_pow]
  have e := border_from_top hn (s.degree t.bp) h₁ ((t.first.initial_top t.bp).trans hp)
  have f := border_from_top hn (s.degree t.bp) h₂ ((t.second.initial_top t.bp).trans hq)
  have hne := mul_ne_zero (C_ne_zero.mpr hu) (GD.unit_monic hn).ne_zero
  have h₀ : (C u*GD.unitLeading (col H)).rootMultiplicity z = 3 := by
    rw [rootMultiplicity_mul hne,rootMultiplicity_C,zero_add,GD.unit_order hn,ht]
  have hx := hv.next (by decide) t.ap t.bp t.first t.second (j := 33) (M := 200) rfl (by decide)
  obtain ⟨w,hw,he⟩ := TripleTrace.half (m := 21) hx (by decide)
    (h.first.column_degree t.ap t.bp t.first)
    (mirror_even t.first (by decide) (by decide) (by decide))
    (mirror_even t.second (by decide) (by decide) (by decide))
    hz (by erw [e,order_pow hne,h₀]) (by decide) (by decide) (by decide)
  have hw' : w = 0 := by linear_combination -he/2
  subst w
  obtain ⟨G,hG,hg⟩ := order_factor hne z
  rw [h₀] at hG
  have hh := inward_source t.first t.second hj
  have hj' : localJac 70 100 (focus 1 2 42 P) (focus 1 2 60 Q) =
      MvPolynomial.C (2*J)*x K^165 := by
    norm_num at hh
    rw [map_mul]
    exact hh
  obtain ⟨A,B,W,ha,hd,hr,hdv⟩ := (h.child t c s z ht (by decide)).contribution e f
    (centerFace_source hj' z) (by decide +kernel) (a := 33) (b := 10) (by decide)
    rfl (d := 1) rfl (by decide) rfl (by decide) hG hw
  exact nonzero ha (by norm_num [hJ]) hd (by simpa using hr) hdv

end Six

theorem six (g : Routed P Q H z 7 10 24 8 24 8 4 1 8 3 6 ⟨24,8,[]⟩) : False := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 5) rfl rfl
  obtain ⟨a,ha,ho,_⟩ := Cover.orbit g.toBranch
  have hz := ho a rfl
  obtain ⟨w,hw,hv⟩ := h.power_sum (G := 224) (H := 320) (p := 1) (i := 26)
    (j := 99) (N := 240) (k := 6) (xs := [a]) (by decide)
    (Cover.positive_zero g.toBranch).1 (by decide) (by simp [ha.symm]) (by simpa using hz)
    rfl rfl (by decide) rfl (by decide) (by decide) (by
      intro b hb _
      have ht := Cover.two_orders h.monic.ne_zero (show b ≠ a by simpa using hb)
      rw [h.degree,hz] at ht
      constructor <;> omega)
  obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero a
  rw [hz] at hF
  have ht := hv a (by simp)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at hw
  rw [hw,pow_one] at ht
  exact Six.split (h.chart hz (by decide)) hn (centered_top h.first hF)
    (centered_top h.second hF) h.jn (h.centered a) ht

end J2.ThreeTwentyThree
