module

public import J2.Seven360.Four
public import J2.Seven360.Sharp
public import J2.Poles.SharpBox
public import J2.Poles.Rescale
public import J2.Residue.Dilate

/-! # The sevenfold configurations and affine normalization -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

structure Pattern (f : K[X]) (z : K) : Prop where
  root : f.rootMultiplicity z = 7
  upper : ∀ y : K, f.rootMultiplicity y ≤ 1 ∨ f.rootMultiplicity y = 7

theorem pattern {g l : ℕ} (h : Branch P Q H z g 2 3 l b 4 1 4 3 7)
    (hb : b = 12 ∨ b = 20 ∨ b = 24) (hl : l+4 = 4*b) :
    Pattern (GD.unitLeading (col H)) (z^4) := by
  obtain ⟨L,κ,ho,hz⟩ := h.positions
  have hh := h.column_positions ho
  have hc : ((Sieve.Edge.mk l b 4 1 4 3 7).corners 2 3).all (fun t =>
      t.2.all fun i => decide (i ≤ 1 ∨ i = 7)) = true := by
    rcases hb with rfl|rfl|rfl
    · rw [show l = 44 by omega]; decide +kernel
    · rw [show l = 76 by omega]; decide +kernel
    rw [show l = 92 by omega]; decide +kernel
  have hp := List.all_eq_true.mp hc _ (h.corners ho hz)
  refine ⟨by rw [hh.order (pow_ne_zero 4 h.root_ne),pow_one,hz],?_⟩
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
theorem Pattern.collect (p : Pattern f z) (h : Face 2 3 4 3 b P Q f J) (hb : 0 < b) :
    ∃ M, Sites b P Q f J (group f 7) M ∧ z ∈ group f 7 := by
  obtain ⟨M,g⟩ := sites (s := group f 7) h hb
    (fun _ ht => (mem_group (by decide : 0 < 7)).mp ht)
    (fun t ht => (p.upper t).resolve_right (mt (mem_group (by decide : 0 < 7)).mpr ht))
  exact ⟨M,g,(mem_group (by decide : 0 < 7)).mpr p.root⟩


open Moment

omit [CharZero K] in
theorem Sites.transform (h : Sites 24 P Q f J s M) (hc : s.card = 3) :
    ∃ (U V : Plane K) (F N : K[X]) (j t : K), t ≠ 0 ∧ t ≠ 1 ∧ Sites 24 U V F j {t,1,0} N ∧
      (∀ n, AtIndex P Q 48 n 4 0 → AtIndex U V 48 n 4 0) ∧
      (Box P 8 48 → Box U 8 48) ∧ (Box Q 12 72 → Box V 12 72) := by
  obtain ⟨r,p,q,hr,hq,hp,rfl⟩ := Finset.card_eq_three.mp hc
  have hd := sub_ne_zero.mpr hp
  let t := (r-q)/(p-q)
  have ht : (p-q)*t = r-q := mul_div_cancel₀ _ hd
  have ht' : t ≠ 1 := by
    intro he
    rw [he,mul_one] at ht
    exact hr (sub_left_inj.mp ht.symm)
  have h₀ := h.translate q
  obtain ⟨j,h'⟩ := h₀.rescale hd
  have he (y : K) :
      (scaled (p-q) 24 (f.comp (X+C q))).rootMultiplicity y = f.rootMultiplicity ((p-q)*y+q) := by
    rw [scaled_order_at hd h₀.monic.ne_zero,order_comp h.monic.ne_zero (by simp),eval_add,eval_X,eval_C]
  have he' (y : K) : (p-q)*y+q ∈ ({r,p,q} : Finset K) ↔ y ∈ ({t,1,0} : Finset K) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rw [← eq_sub_iff_add_eq,← eq_sub_iff_add_eq,← eq_sub_iff_add_eq,sub_self,← ht]
    conv_lhs =>
      arg 2; arg 1; rhs
      rw [← mul_one (p-q)]
    rw [mul_right_inj' hd,mul_right_inj' hd,mul_eq_zero,or_iff_right hd]
  obtain ⟨N,H⟩ := sites (s := {t,1,0}) h' h.size
    (fun y hy => (he _).trans (h.order _ ((he' _).mpr hy)))
    (fun y hy => (he _).trans_le (h.light _ (mt (he' _).mp hy)))
  refine ⟨_,_,_,_,_,t,div_ne_zero (sub_ne_zero.mpr hq) hd,ht',H,?_,?_,?_⟩
  · rintro n ⟨B,R,p,hR⟩
    refine ⟨_,_,(p.shift q).scale 1 hd (inv_ne_zero (pow_ne_zero _ hd)) _,?_⟩
    rw [entry_dilate,shift_entry p.low (by decide),hR,mul_zero]
  · intro hP
    exact ⟨(hP.centered q).left.dilate _ _ _,(hP.centered q).right.dilate _ _ _⟩
  intro hQ
  exact ⟨(hQ.centered q).left.dilate _ _ _,(hQ.centered q).right.dilate _ _ _⟩

end J2.Seven360
