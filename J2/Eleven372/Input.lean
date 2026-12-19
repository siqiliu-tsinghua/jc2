module

public import J2.TwoTwentyEight.First
public import J2.Path.Apply
public import J2.Poles.Rescale
public import J2.Poles.Nodes

/-! # Two elevenfold points on the column of degree twenty-four -/

@[expose] public section
noncomputable section
namespace J2.Eleven372
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R H T U V W : Plane K} {z w a b J u L v t : K} {f g M F A B G : K[X]}
    {i j k d n : ℕ}

def base (K : Type*) [Field K] : K[X] := X^2-X

def light (a b : K) : K[X] := base K+C a*X+C b

structure Pair (P Q : Plane K) (f : K[X]) (J a b : K) : Prop
    extends Face 3 4 3 2 24 P Q f J where
  zero : f.rootMultiplicity 0 = 11
  one : f.rootMultiplicity 1 = 11
  simple : ∀ t : K, t ≠ 0 → t ≠ 1 → f.rootMultiplicity t ≤ 1
  factor : f = base K^11*light a b
  nz : b ≠ 0
  unit : a+b ≠ 0

theorem pattern {d : ℕ} (h : Branch P Q H z d 3 4 69 24 3 1 3 2 11) :
    (GD.unitLeading (col H)).rootMultiplicity (z^3) = 11 ∧
    ∀ y : K, (GD.unitLeading (col H)).rootMultiplicity y ≤ 1 ∨
      (GD.unitLeading (col H)).rootMultiplicity y = 11 := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk 69 24 3 1 3 2 11).corners 3 4).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 11)) = true := by decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  refine ⟨by rw [hh.order (pow_ne_zero 3 h.root_ne),pow_one,hz],?_⟩
  intro t
  by_cases he : t = 0
  · subst t
    have hn := (Cover.positive_zero h).2
    omega
  rw [hh.order he,pow_one]
  by_cases hl : L.rootMultiplicity t ≤ 1
  · exact Or.inl hl
  have hm := (Opposite.masses_mem L).mpr ⟨t,(GD.root_mem hh.ne).mpr (by omega),rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp hp _ hm)

omit [CharZero K] in
theorem normalized (h : Face 3 4 3 2 24 P Q f J)
    (hz : f.rootMultiplicity 0 = 11) (hw : f.rootMultiplicity 1 = 11)
    (hu : ∀ y, f.rootMultiplicity y ≤ 1 ∨ f.rootMultiplicity y = 11) :
    ∃ a b, Pair P Q f J a b := by
  obtain ⟨M,hm,hf,hn⟩ := group_factor h.monic (by decide : 0 < 11)
  have hd := h.degree
  rw [hf,natDegree_mul ((nodes_monic _).pow _).ne_zero hm.ne_zero,natDegree_pow,
    nodes_degree] at hd
  have hs : ({0,1} : Finset K) ⊆ group f 11 := by
    intro y hy
    rw [mem_group (by decide : 0 < 11)]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  have he := Finset.eq_of_subset_of_card_le hs (by simp;omega)
  rw [← he,show nodes {0,1} = base K by simp [nodes,base];ring] at hf
  rw [← he,show ({0,1} : Finset K).card = 2 by simp] at hd
  have hl : ∀ y, f.rootMultiplicity y = 11 → M.eval y ≠ 0 := by
    intro y hy hn'
    have hc := (rootMultiplicity_pos hm.ne_zero).mpr hn'
    rw [hn,ite_eq_left hy] at hc
    omega
  have hm' : M.natDegree = 2 := by omega
  have hq : M = light (M.coeff 1+1) (M.coeff 0) := by
    have h₀ := hm.coeff_natDegree
    rw [hm'] at h₀
    conv_lhs => rw [M.as_sum_range_C_mul_X_pow]
    rw [hm']
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,h₀,light,base,map_add,map_one]
    ring
  refine ⟨_,_,h,hz,hw,?_,hf.trans (congrArg (base K^11*·) hq),
    by rw [coeff_zero_eq_eval_zero];exact hl 0 hz,?_⟩
  · intro y h₀ h₁
    refine (hu y).resolve_right (mt (mem_group (by decide : 0 < 11)).mpr ?_)
    simp [← he,h₀,h₁]
  have h₁ := hl 1 hw
  rw [hq] at h₁
  simpa [light,base] using h₁

theorem input (g : Routed P Q H z 3 4 69 24 69 24 3 1 3 2 11 ⟨69,3,[]⟩) :
    ∃ U V W : Plane K, ∃ f J a b, Pair U V f J a b ∧ Poles.Data 3 4 3 2 24 4 U V W f J := by
  obtain ⟨_,_,_,_,h,_,_⟩ := Cover.full g.toBranch (γ := 4) rfl rfl
  obtain ⟨hz,hu⟩ := pattern g.toBranch
  let f := (GD.unitLeading (col H)).comp (X+C (z^3))
  have ho (y : K) : f.rootMultiplicity y = (GD.unitLeading (col H)).rootMultiplicity (y+z^3) := by
    rw [show f = _ from rfl,order_comp h.monic.ne_zero (by rw [derivative_add,derivative_C];simp),eval_add,eval_X,eval_C]
  have h₀ : f.rootMultiplicity 0 = 11 := by rw [ho,zero_add,hz]
  have h' := h.translate (z^3)
  by_cases he : ∃ w : K, w ≠ 0 ∧ f.rootMultiplicity w = 11
  · obtain ⟨w,hw,h₁⟩ := he
    obtain ⟨U,V,W,J,h''⟩ := h'.rescale hw (by decide) (by decide)
    have h₂ (y : K) : (scaled w 24 f).rootMultiplicity y = f.rootMultiplicity (w*y) :=
      scaled_order_at hw h'.monic.ne_zero y
    obtain ⟨a,b,ht⟩ := normalized h''.toFace (by rw [h₂,mul_zero,h₀]) (by rw [h₂,mul_one,h₁])
      (fun y => by rw [h₂,ho]; exact hu _)
    exact ⟨_,_,_,_,_,_,_,ht,h''⟩
  exfalso
  refine TwoTwentyEight.Full.impossible (p := 7) ⟨h',by decide,h₀,?_⟩ (by decide)
  intro w hw
  have hx := hu (w+z^3)
  rw [← ho] at hx
  exact hx.resolve_right (fun ht => he ⟨w,hw,ht⟩)

end J2.Eleven372
