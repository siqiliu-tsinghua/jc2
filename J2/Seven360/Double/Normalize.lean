module

public import J2.Seven360.Double.Prepared

/-! # Assembly of the two-center normalization -/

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


open RationalMinors

set_option maxHeartbeats 680000 in
theorem normalize (g : Route P Q H z) :
    ∃ U V f M J v w s A D L W, Prepared (K := K) U V f M J v w s A D L W := by
  obtain ⟨T,h⟩ := g.centered.toNormal.horizontal_data
  have hy : Bound (axis 1) P 40 := (h.minimal.horizontal h.left).bound
  obtain ⟨A,L,ha,p,he⟩ := pure_rows hy h.top_orders.1 Q
  obtain ⟨h₀,_,_⟩ := origin g h p ha
  obtain ⟨hs,hs',ht,c,hc,hh⟩ := places g h p ha
  let s := group (row T) 12
  obtain ⟨a,b,j,h₁,h₂,hf⟩ := Cover.face_coordinates g.toBranch
  have hm : mixed (↑(4:ℕ)) (↑(1:ℕ)) = dir (-1) 4 := by funext i; fin_cases i <;> simp
  have hp := g.leading_left.bound.C_mul a
  have hq := g.leading_right.bound.C_mul b
  simp only [hm] at hf hp hq
  rw [← reindex_C_mul,← reindex_C_mul] at hf
  let U := reindex (dir (-1) 4) 8 1 (MvPolynomial.C a*P)
  let V := reindex (dir (-1) 4) 12 1 (MvPolynomial.C b*Q)
  have hu : Bound (axis 1) U 40 := reindex_y _ (hy.C_mul a)
  obtain ⟨hd,B,N,hB,t,hN⟩ := unscale p h₁ hp hq ha h.top_orders.2.1
  obtain ⟨q,hq'⟩ := depress hu hd
  have hS := shifted_rows t q
  have hd' := mul_ne_zero ha (show slice P 40 ≠ 0 from h.top_orders.1)
  have hZ : N 0 = 0 := by
    have h₀' := hN 0 (by decide)
    rw [h₀,mul_zero,zero_mul] at h₀'
    exact (mul_eq_zero.mp h₀').resolve_right hd'
  obtain ⟨M,t',_⟩ := collect g hf
  obtain ⟨v,w,hvw,hvw'⟩ := two_sites g
  rw [hvw'] at t'
  change Sites 20 U V _ j {v,w} M at t'
  change (slice U 40).natDegree = 48 at hd
  change Rows U V 40 6 B N at t
  obtain ⟨F,M',hM⟩ := move_sites t' q
  have hE := finite_rows h p ha he hs
    (fun _ h' => (mem_group (by decide : 0 < 12)).mp h') ht (b/a) q
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,prepared hM (by simpa using hvw) ?_
    (hu.translateY q) hs' hs hB hS hq' hE ?_ ?_ (mul_ne_zero (div_ne_zero h₂ h₁) hc) ?_⟩
  · rwa [hu.translateY_top]
  · intro l hl
    rw [hu.translateY_top]
    exact cleared_shift q hN hl
  · simp [shifted,hZ]
  rw [hu.translateY_top,shifted_eq,Finset.sum_range_one,hZ,mul_zero,add_zero,map_mul]
  apply mul_right_cancel₀ hd'
  have hN' : N 1*(A*slice P 40) = C (b/a)*X^12*L 1*(B*slice U 40) := hN 1 (by decide)
  linear_combination nodes s*hN'+C (b/a)*X^4*(B*slice U 40)*hh

end Double

end J2.Seven360
