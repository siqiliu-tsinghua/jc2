module

public import J2.Fifteen378.Trace
public import J2.Cover.Recover
public import J2.Cover.Grid

/-! # Descent of the width-eight-thirds split to five cubic orbits -/

@[expose] public section
noncomputable section
namespace J2.Fifteen378
open Polynomial Residue Poles Cluster

variable {K : Type*} [Field K] {P Q H : Plane K} {f A l₀ : K[X]}
    {J u : K}

open scoped Classical
open Opposite

variable [CharZero K] [IsAlgClosed K]

private theorem impossible_sum (h : Clock 10 6 f A 1) (ho : Orbits f l₀ 3 0)
    (hf : f.Monic) (hl : masses l₀ = [1,1,1,1,1]) (hu : u ≠ 0)
    {W : K → K} (hs : (∑ a ∈ l₀.roots.toFinset, W a) = 0)
    (hw : ∀ a ∈ l₀.roots.toFinset, W a^2*EightCycles.weight l₀ a = u) : False := by
  obtain ⟨t,ht,he⟩ := positions h ho hf hl
  have hn : l₀.roots.toFinset.card = 5 := by
    simpa [masses] using (show (masses l₀).length = 5 by rw [hl]; rfl)
  have h₀ (i : K) (hi : i ∈ l₀.roots.toFinset) : model (i/t) = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 5 ht)
    rw [mul_zero,← eval_model,mul_div_cancel₀ _ ht,← he]
    exact (mem_roots ho.ne).mp (Multiset.mem_toFinset.mp hi)
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (5159780352*t^14/u) (by decide : 0 < 2)
  have h₁ (i : K) (hi : i ∈ l₀.roots.toFinset) :
      (W i*d)^2 = inverseWeight (i/t) := by
    have hh := transform (h₀ i hi) ht (u := u) (v := W i) (by
      rw [mul_div_cancel₀ _ ht,← he]
      exact hw _ hi)
    rw [mul_pow,hd,hh,mul_right_comm,div_mul_div_cancel₀ (by
      exact mul_ne_zero (by norm_num) (pow_ne_zero 14 ht)),div_self hu,one_mul]
  refine trace_obstruction hn (W := fun i => W i*d)
    (by rw [← Finset.sum_mul,hs,zero_mul]) ?_ ?_
  · intro i hi
    rw [h₁ i hi]
    exact square_root (h₀ _ hi)
  intro i hi j hj hij
  rw [h₁ _ hi,h₁ _ hj] at hij
  exact (div_left_inj' ht).mp (inverse_injective (h₀ _ hi) (h₀ _ hj) hij)

theorem cubic (h : Face 2 3 6 10 15 P Q f J) (ho : Orbits f l₀ 3 0)
    (hl : masses l₀ = [1,1,1,1,1])
    (hp : Cover.Character 1 3 0 P) (hq : Cover.Character 1 3 0 Q)
    (hv : AtIndex P Q 30 160 10 0) : False := by
  have h₀ : border P = C 1*f^2 := by rw [h.first,map_one,one_mul]
  obtain ⟨W,hW,hw⟩ := hv.root_sum (r := 2) (m := 15) h₀ one_ne_zero h.monic h.degree
    (by decide) (by decide) (by decide)
  have hh (z : K) (hz : z ∈ f.roots.toFinset) : z ≠ 0 ∧ f.rootMultiplicity z = 1 := by
    have hn : z ≠ 0 := by
      rintro rfl
      rw [GD.root_mem ho.full_ne,ho.order_zero] at hz
      contradiction
    have ht := (GD.root_mem ho.full_ne).mp hz
    rw [ho.order hn] at ht ⊢
    exact ⟨hn,by simpa [hl] using (masses_mem l₀).mpr ⟨_,(GD.root_mem ho.ne).mpr ht,rfl⟩⟩
  have hw' (z : K) (hz : z ∈ f.roots.toFinset) :
      Value (center z P) (center z Q) 2 160 10 (W z) := by
    have he := hw z ((mem_roots ho.full_ne).mp (Multiset.mem_toFinset.mp hz))
    rw [(hh z hz).2] at he
    exact he
  have hc (z : K) (hz : z ∈ f.roots.toFinset) (y : K) (hy : y ∈ f.roots.toFinset)
      (he : y^3 = z^3) : W z = W y :=
    Cover.agree hp hq (by decide) (by decide : 1*1 ≡ 1 [MOD 3])
      (by decide) (by decide) (by decide) (hh _ hz).1 he (hw' _ hz) (hw' _ hy)
  have hs (z : K) (hz : z ∈ f.roots.toFinset) :
      W z^2*((derivative f).eval z)^3 = J/12 := by
    apply (eq_div_iff (by norm_num : (12:K) ≠ 0)).mpr
    linear_combination simple_signal h (hh _ hz).2 (hw' _ hz)
  obtain ⟨w,hw,ht⟩ := EightCycles.descend ho hW hc hs
  obtain ⟨S,hS⟩ := h.clock
  exact impossible_sum hS ho h.monic hl
    (div_ne_zero (div_ne_zero h.jn (by norm_num)) (by norm_num)) hw ht

theorem width_cubic (h : Base P Q f J) (s : Branching P Q H l₀ 8 3 6 10)
    (h₀ : (col H).rootMultiplicity 0 = 0) (hl : masses l₀ = [1,1,1,1,1])
    (hv : Value P Q 30 320 46 0) : False := by
  obtain ⟨α,β,L,hα,_,hf⟩ := normalized_child h.chart_zero s.tie s.cut s.split
  have ho := s.orbits
  rw [h₀] at ho
  exact cubic hf ho hl
    ((s.tie.first.focus_character (u := 1) s.tie.bp (by decide) (by decide)).scale α)
    ((s.tie.second.focus_character (u := 1) s.tie.bp (by decide) (by decide)).scale β)
    ((hv.next (by decide) s.tie.ap s.tie.bp s.tie.first s.tie.second (j := 10)
      (M := 160) rfl (by decide)).scale_zero hα β)

end J2.Fifteen378
