module

public import J2.MomentOrder.Zoom

/-! # The order estimate for an arbitrary moment with vanishing predecessors -/

@[expose] public section
noncomputable section
namespace J2.MomentOrder
open Polynomial Residue Moment

variable {K : Type*} [Field K] {P Q B D R S T : Plane K} {f g : K[X]}
    {m k d p q i j N E F : ℕ} {c : ℤ} {v w z : K}

open scoped Classical
variable [CharZero K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private theorem positive (h : Piece P (y K^d*Q) B R k N) (hk : 0 < k)
    (hs : Ratio P Q E F c) (hc : c*k ≤ E) (hi : i+2*E < N)
    (hh : ((E:ℤ)+i-F)*k < ((d:ℤ)+1)*E) (hn : entry R i (k-1) ≠ 0) : 0 < E := by
  by_contra! hle
  have he : E = 0 := by omega
  subst E
  simp only [Nat.cast_zero,mul_zero] at hh
  exact Ratio.endpoint h hk (by omega : i < N) hn (hs.multiply _) hc hh rfl

set_option maxHeartbeats 750000 in
/-- At a single centered point the lower moments need only vanish
strictly before the index under consideration. -/
theorem centered (h : Piece P (y K^d*Q) B R k N) (he : border B = X^k) (hk : 0 < k)
    (hs : Ratio P Q E F c) (hc : c*k ≤ E) (hi : i+2*E < N)
    (hh : ((E:ℤ)+i-F)*k < ((d:ℤ)+1)*E) (h₀ : Initial P Q B k N i d) :
    entry R i (k-1) = 0 := by
  by_contra hn
  induction k using Nat.strong_induction_on generalizing P Q B R d N i E F c with
  | h k ik =>
    induction E using Nat.strong_induction_on generalizing P Q B R d N i F c with
    | h E id =>
      have hE := positive h hk hs hc hi hh hn
      have hp := h.starts hk he (by omega)
      obtain ⟨a,b,ha,hb,hle,hw,ht⟩ := slope hp hk hE
      have hy : zoom a b (y K^d) = x K^(a*d)*y K^d := by
        rw [map_pow,show zoom a b (y K) = x K^a*y K from subst_y _ _,mul_pow,pow_mul]
      obtain ⟨j,n,T,hj,hN',hN₁,hT,hn'⟩ := h.gain hk he hi hn ha hb hle hw hy
      have h₁ := Nat.mul_lt_mul_of_pos_left (by omega : E < N) hb
      have hh' := shift hh hk hb hle hj
      have hu := h₀.zoomed hk he ha hb hw (show a*k+(a*d+n) ≤ b*N by omega) hj
      have hs' := hs.change hp hk hc hle hw
      have hc' := shift_excess hc hle
      have hE' := positive hT hk hs' hc' hN₁ hh' hn'
      obtain ⟨z,l,r,q,D,S,hl,hlk,hz,hr,_,hprop,hS,hD,hZ,hv⟩ :=
        pick hT hk (by omega) hu hn'
      have hhs := restrict hh' hl hr hprop
      have hcs := less_count hc' hlk
      have hjs := hs'.centered z
      rcases hlk.eq_or_lt with rfl|hlt
      · obtain ⟨hcop,hwide⟩ := ht (by omega)
        have heq := integer_of_full hp hk ha hb hcop hwide hw hz
        have hslt : b*E-a*l < E := by rw [heq,one_mul]; have := Nat.mul_pos ha hl; omega
        exact id _ hslt hS hD hjs hcs (by omega) hhs hZ hv
      exact ik _ hlt hS hD hl hjs hcs (by omega) hhs hZ hv

/-- For the d-th moment, vanishing of the previous d moments multiplies
the single-residue order by d+1, for arbitrary multiplicities. -/
theorem order (h : Piece P (y K^d*Q) B R m N) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+2*E < N)
    (hh : ((E:ℤ)+i-F)*m < ((d:ℤ)+1)*E) (h₀ : Initial P Q B m N (i+1) d) :
    entry R i (m-1) = 0 := by
  by_contra hn
  obtain ⟨z,k,j,q,D,S,hk,hkm,_,hj,_,he,hS,hD,hZ,hv⟩ := pick h hm (by omega) h₀ hn
  exact hv (centered hS hD hk (hs.centered z) (less_count hc hkm) (by omega)
    (restrict hh hk hj he) hZ)

end J2.MomentOrder
