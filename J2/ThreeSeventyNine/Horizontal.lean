module

public import J2.ThreeSeventyNine.Table
public import J2.ThreeSeventyNine.Doubles

/-! # The two possible large poles of the fourth trace at height 21 -/

@[expose] public section
noncomputable section
namespace J2.ThreeSeventyNine
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H R : Plane K} {z J : K} {f : K[X]}
open Sieve
variable {T : Plane K} {t : K} {A : K[X]}

/-- Every heavy point of the same row sees the same list of horizontal
multiplicities. This distinguishes the masses 35 and 70 from other rows. -/
theorem sites35 (h : Horizontal P Q T 2 3 105 21)
    (hm : 35 ∈ Opposite.masses (row T) ∨ 70 ∈ Opposite.masses (row T))
    (ht : 21 < (row T).rootMultiplicity t) :
    35 ∈ Opposite.masses (row T) ∧
      ((row T).rootMultiplicity t = 35 ∧ ∃ H z,
          Branch (translateX t P) (translateX t Q) H z 126 2 3 35 21 7 4 7 3 5) ∨
    35 ∈ Opposite.masses (row T) ∧
      ((row T).rootMultiplicity t = 70 ∧ ∃ H z,
          Branch (translateX t P) (translateX t Q) H z 126 2 3 70 21 7 2 7 5 2) := by
  obtain ⟨L,a,N,B,u,v,D,c,k,path,hg,he,hl⟩ := h.routed ht (lo := 378) (hi := 379)
    (by decide) (by decide)
  have hx : track 2 3 105 21 N B u v D c k path (Opposite.masses (row T)) ∈ afterNine 378 379 := by
    refine List.mem_filter.mpr ⟨hg.remaining_mem hl,?_⟩
    simp only [Track.nine,track,Nat.add_sub_cancel,Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (nine_excludes hg.centered.toNormal)
  have hs : (afterNine 378 379).all (fun x => decide (x.candidate.g = 126 →
      x.candidate.shape.r = 2 → x.candidate.shape.s = 3 → x.height = 21 →
      (35 ∈ x.horizontal ∨ 70 ∈ x.horizontal) →
      35 ∈ x.horizontal ∧
        ((x.route.endpoint = 35 ∧ x.candidate.shape.edge = Edge.mk 35 21 7 4 7 3 5) ∨
         (x.route.endpoint = 70 ∧ x.candidate.shape.edge = Edge.mk 70 21 7 2 7 5 2)))) = true := by
    rw [to379]; decide +kernel
  have hu := of_decide_eq_true (List.all_eq_true.mp hs _ hx) rfl rfl rfl rfl hm
  simp only [track,Edge.mk.injEq] at hu
  rcases hu with ⟨hw,⟨hq,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩|⟨hq,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · exact .inl ⟨hw,he.symm.trans hq,_,_,hg.toBranch⟩
  exact .inr ⟨hw,he.symm.trans hq,_,_,hg.toBranch⟩

theorem no_pair (h : Horizontal P Q T 2 3 105 21)
    (ho : (row T).rootMultiplicity 0 = 35 ∨ (row T).rootMultiplicity 0 = 70) : False := by
  have h₀ : 21 < (row T).rootMultiplicity 0 := by omega
  have hm := (Opposite.masses_mem _).mpr
    ⟨0,(GD.root_mem h.ne).mpr (by omega),rfl⟩
  have hw : 35 ∈ Opposite.masses (row T) := by
    have hu := sites35 h (t := 0) (by rcases ho with he|he <;> rw [he] at hm <;> tauto) h₀
    exact hu.elim And.left And.left
  have hp := h.minimal.horizontal h.left
  have hq := h.minimal.horizontal_right h.right
  obtain ⟨n,R,hr⟩ := fraction hp.bound (by decide) (hq.bound.pow 3)
  have ha := pow_ne_zero n h.top_orders.1
  have hd := mul_ne_zero ha h.top_orders.1
  have hn : slice R 41 ≠ 0 := by
    obtain ⟨t,_,ht⟩ := (Opposite.masses_mem _).mp hw
    rcases sites35 h (Or.inl hw) (by rw [ht]; decide) with
      ⟨_,_,L,w,hg⟩|⟨_,he,_⟩
    · have hs := h.translate t
      have hf := hr.translate t
      rw [map_pow] at hf
      have hx := (ThreeNineteen.quint_pole hg (hs.minimal.horizontal hs.left) hf (by
        rw [slice_translateX,← mul_comp]
        exact mt comp_X_add_C_eq_zero_iff.mp hd)).1
      rw [slice_translateX] at hx
      exact mt comp_X_add_C_eq_zero_iff.mpr hx
    omega
  obtain ⟨t,ht,he⟩ := h.large_power_pole hr (by decide) ha hn (by decide : 5*21 ≤ 105)
    (by decide : 35+105 < 35*5)
  have hs := h.translate t
  have hf := hr.translate t
  rw [map_pow] at hf
  norm_num at he
  rcases sites35 h (Or.inl hw) ht with ⟨_,hi,L,w,hg⟩|⟨_,hi,L,w,hg⟩
  · have hu := (ThreeNineteen.quint_pole hg (hs.minimal.horizontal hs.left) hf (by
      rw [slice_translateX,← mul_comp]
      exact mt comp_X_add_C_eq_zero_iff.mp hd)).2
    rw [slice_translateX,slice_translateX,← mul_comp,order_comp hd (by simp),
      order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at hu
    norm_num at hu
    omega
  have hu := double_bound hg (hs.minimal.horizontal hs.left) hf (by
    rw [slice_translateX,← mul_comp]
    exact mt comp_X_add_C_eq_zero_iff.mp hd) (by
    rw [slice_translateX]; exact mt comp_X_add_C_eq_zero_iff.mp hn)
  rw [slice_translateX,slice_translateX,← mul_comp,order_comp hd (by simp),
    order_comp hn (by simp),eval_add,eval_X,eval_C,zero_add] at hu
  norm_num at hu
  omega

theorem eight (g : Routed P Q H z 2 3 105 21 35 21 7 4 7 3 5 ⟨35,7,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  exact no_pair h (.inl (h.order_zero g.centered))

theorem twentyFour (g : Routed P Q H z 2 3 105 21 70 21 7 2 7 5 2 ⟨70,7,[]⟩) : False := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  exact no_pair h (.inr (h.order_zero g.centered))

end J2.ThreeSeventyNine
