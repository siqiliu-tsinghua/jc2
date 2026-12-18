module

public import J2.Seven360.Double.Second
public import J2.RationalMinors.Shift

/-! # The first rational moment has an exact eighth-order pole -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

namespace Double

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q H L T R U V W Z : Plane K} {z a J r ε : K} {f M A B D E : K[X]}
    {b i j k l m n d : ℕ} {s : Finset K}

variable {w : K} {L' : ℕ → K[X]}

open RationalMinors Minors

theorem two_sites (g : Route P Q H z) :
    ∃ v w : K, v ≠ w ∧ group (GD.unitLeading (col H)) 7 = {v,w} := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  obtain ⟨U,V,B,W,j,hf,hw,_,hh⟩ := single_series g.toBranch h
    (fun t ht => by have := choices g h ht; omega) (by decide)
    (by decide : 0 < 96) (e := 8) rfl (by decide : 0 < 5) (by decide)
  obtain ⟨M,t,hz⟩ := collect g hf
  generalize hs : group (GD.unitLeading (col H)) 7 = s at t hz ⊢
  have hc := Finset.card_pos.mpr ⟨_,hz⟩
  have hd := t.width
  by_cases he : s.card = 2
  · exact Finset.card_eq_two.mp he
  obtain ⟨r,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨Z,c⟩ := t.clear
  have hr : r ∈ ({r} : Finset K) := by simp
  obtain ⟨G,L,hG,hg,eq⟩ := c.proper t 1 (k := 6) (by simp) (n := 96) (by decide)
    (i := 4) (by decide) (a := 0) (by simpa using
      (show AtIndex U V 40 96 4 0 from ⟨B,W,hw,hh _ (by decide) (by decide)⟩))
  obtain ⟨D,hD⟩ := c.dvd t (i := 4) (k := 6) (by decide)
  have he : G = nodes {r}^6*nodes (({r} : Finset K).erase r)*D-nodes {r}^7*L := by
    rw [eq,hD,one_mul,show nodes (({r} : Finset K).erase r) = 1 by simp [nodes],mul_one]
  rw [proper_value hr (by simp) hG he] at hg
  exact False.elim ((c.angular t hr (a := 1) one_ne_zero).1
    (by simp [ray,Seven348.Cleared.lead hr hD,hg]))

omit [CharZero K] [IsAlgClosed K] in
theorem scale_rows {a b : K} (p : Rows P Q 40 6 A L') (ha : a ≠ 0) :
    Rows (MvPolynomial.C a*P) (MvPolynomial.C b*Q) 40 6 A (fun i => C b*L' i) := by
  intro i hi
  obtain ⟨R,hr,he⟩ := p i hi
  obtain ⟨D,hD⟩ := hr.data
  refine ⟨MvPolynomial.C b*R,⟨hr.low.C_mul _,MvPolynomial.C (a⁻¹*b)*D,?_⟩,
    by rw [slice_scale,he]⟩
  have hc : MvPolynomial.C a * MvPolynomial.C (a⁻¹*b) = (MvPolynomial.C b : Plane K) := by
    rw [← map_mul,← mul_assoc,mul_inv_cancel₀ ha,one_mul]
  rw [mul_left_comm (y K^i),mul_left_comm (along A),hD]
  linear_combination -P*D*hc

set_option maxHeartbeats 900000 in
theorem origin (g : Route P Q H z) (h : Horizontal P Q T 2 3 100 20)
    (p : Rows P Q 40 6 A L') (ha : A ≠ 0) :
    L' 0 = 0 ∧ L' 1 ≠ 0 ∧
      (A*slice P 40).rootMultiplicity 0 = (L' 1).rootMultiplicity 0+8 := by
  obtain ⟨R,hr,he⟩ := p 0 (by decide)
  rw [pow_zero,one_mul] at hr
  have h₀ : L' 0 = 0 := he.symm.trans (vanish g h hr ha)
  obtain ⟨a,b,j,h₁,h₂,hf⟩ := Cover.face_coordinates g.toBranch
  have hm : mixed (↑(4:ℕ)) (↑(1:ℕ)) = dir (-1) 4 := by funext i; fin_cases i <;> simp
  have hp := g.leading_left.bound.C_mul a
  have hq := g.leading_right.bound.C_mul b
  simp only [hm] at hf hp hq
  rw [← reindex_C_mul,← reindex_C_mul] at hf
  obtain ⟨M,t,_⟩ := collect g hf
  obtain ⟨v,w,hvw,hs⟩ := two_sites g
  rw [hs] at t
  have hd := mul_ne_zero ha (mul_ne_zero (C_ne_zero.mpr h₁) h.top_orders.1)
  have hu : A*slice (MvPolynomial.C a*P) 40 ≠ 0 := by rw [slice_scale]; exact hd
  obtain ⟨hn,hord⟩ := (scale_rows (b := b) p h₁).origin
    ((h.minimal.horizontal h.left).bound.C_mul a) (by decide) hp hq t.monic_zero hu
    (by decide : 2 ≤ 6+1) (n := 96) (l := 8)
    (fun u _ => second t hvw (by decide) (fun i hi => u i (by omega)))
  rw [RationalMinors.two,h₀,mul_zero,zero_mul,zero_sub] at hn hord
  have hx := neg_ne_zero.mp hn
  have hv := left_ne_zero_of_mul hx
  have hneg (U : K[X]) : (-U).rootMultiplicity 0 = U.rootMultiplicity 0 := by
    rw [← count_roots,roots_neg,count_roots]
  rw [slice_scale,rootMultiplicity_mul hd,rootMultiplicity_mul (mul_ne_zero (C_ne_zero.mpr h₁)
    h.top_orders.1),rootMultiplicity_C,zero_add,hneg,rootMultiplicity_mul hx,
    rootMultiplicity_mul hv,rootMultiplicity_C] at hord
  rw [rootMultiplicity_mul (mul_ne_zero ha h.top_orders.1)]
  exact ⟨h₀,right_ne_zero_of_mul hv,by norm_num at hord ⊢;omega⟩

end Double

end J2.Seven360
