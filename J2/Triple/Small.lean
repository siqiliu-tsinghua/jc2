module

public import J2.Triple.Inside
public import J2.Local.Unpad

/-! # The cubic and quartic with a common offset coefficient -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Triple
variable {K : Type*} [Field K] {P Q W : Plane K} {J μ a b : K} {m n k : ℕ} {R : ℤ}

abbrev delta := dir 1 (-1)

structure Cap (P : Plane K) (k : ℕ) (μ : K) : Prop where
  bound : Bound delta P ((k:ℤ)-1)
  shape : ∃ a : K, face delta ((k:ℤ)-1) P =
    C a * (x K^k*y K+C μ*x K^(k-1))

theorem Ridge.cap (h : Ridge P n) (ho : Offset W 3)
    (hw : face (dir 1 3) 3 W = C μ*x K^3)
    (hb : Bound (inward 4 1) (slide W P) R)
    (hk : 1 ≤ k) (he : R+n+4 = k) :
    Cap (reindex (inward 4 1) R 1 (slide W P)) k μ := by
  have hv : Bound (dir 1 3) (y K+W) 3 := ho.bound (by decide) (by decide)
  have hs : Bound (dir 1 3) (slide W P) ((n:ℤ)+3) :=
    h.bound.subst (bound_x _ _) hv
  have hh : (k:ℤ)-1 = R+((n:ℤ)+3) := by omega
  refine ⟨by rw [hh]; exact hb.unpad (b := -1) hs,?_⟩
  obtain ⟨c,hc⟩ := h.shape
  have ht := h.bound.face_subst (bound_x K (dir 1 3)) hv
  rw [hc,map_add,(isWeightedHomogeneous_X K _ 0).weightedHomogeneousComponent_same,
    dir_one,show face (dir 1 3) 3 (y K) = y K from
      (isWeightedHomogeneous_X K (dir 1 3) 1).weightedHomogeneousComponent_same,hw,
    map_mul,map_mul,map_pow,subst_C,subst_x,subst_y] at ht
  refine ⟨c,?_⟩
  rw [hh,delta,hb.face_unpad,show (4:ℤ)+ -1 = 3 by decide,slide,ht,reindex_C_mul,
    show x K^n*(y K+C μ*x K^3) = C 1*(x K^n*y K^1)+C μ*(x K^(n+3)*y K^0) by rw [map_one]; ring,
    map_add,reindex_xy,reindex_xy,inward_zero,inward_one,
    show (R-(n* (-1:ℤ)+(↑(1:ℕ):ℤ)* -4)).toNat = k by omega,
    show (R-(↑(n+3:ℕ)* (-1:ℤ)+(↑(0:ℕ):ℤ)* -4)).toNat = k-1 by omega]
  simp

theorem compressed_bound (hp : Level (dir 1 5) P m)
    (hb : Level (inward 4 1) P m) :
    Bound ordinary (reindex (inward 4 1) (m* -4) 1 P) m := by
  have he : dir 1 1 = ordinary := by funext i; simp [dir,ordinary]
  have hh := hb.unpad (b := 1) (S := (m:ℤ)*5) hp
  rw [he,inward_one,show (m:ℤ)* -4 + m*5 = m by ring] at hh
  exact hh

theorem compressed_corner (hp : idx 0 m ∈ P.support) (hb : Level (inward 4 1) P m) :
    idx 0 m ∈ (reindex (inward 4 1) (m* -4) 1 P).support := by
  rw [mem_support_iff,← border_coeff,show (m:ℤ)* -4 = m*inward 4 1 1 from rfl,
    hb.border_reindex]
  have hh := profile_mem (homogeneous_face (inward 4 1) (m*inward 4 1 1) P)
    (by decide : (1:Fin 2) ≠ 0) (by decide)
    (mem_face_iff.mpr ⟨hp,by simp [wt_pair]⟩)
  rwa [idx_right] at hh

theorem Frame.offset_ne (h : Frame P Q J)
    (hp : Level (inward 4 1) (slide W P) 3) : W.coeff (idx 0 0) ≠ 0 := by
  have hh : (border (slide W P)).eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero,border_coeff]
    by_contra hn
    have ht := hp _ (mem_support_iff.mpr hn)
    norm_num [wt_inward] at ht
  intro hz
  rw [← border_coeff,Polynomial.coeff_zero_eq_eval_zero] at hz
  rw [slide,border_subst,Polynomial.eval_comp,map_add,border_y,Polynomial.eval_add,
    Polynomial.eval_X,hz,zero_add] at hh
  exact h.left hh

/-- Here the quartic is first. The signs are fixed by the order of the two components. -/
structure Small (P Q W : Plane K) (J μ : K) : Prop where
  jn : J ≠ 0
  offset : Offset W 3
  constant : W.coeff (idx 0 0) ≠ 0
  lead : face (dir 1 3) 3 W = C μ*x K^3
  source : jac P Q = C J * (x K^4*y K+W)
  dp : Bound ordinary P 4
  dq : Bound ordinary Q 3
  p : Cap P 3 μ
  q : Cap Q 2 μ
  cubic : idx 0 3 ∈ Q.support

theorem Frame.small [CharZero K] [IsAlgClosed K] (h : Frame P Q J) :
    ∃ U V W : Plane K, ∃ μ : K, Small U V W J μ := by
  obtain ⟨W,ho,hp⟩ := h.peel (by decide : 4 ≤ 4)
  obtain ⟨μ,hw⟩ := ho.lead
  have hq := h.fourth ho hp
  have he : localJac 12 16 (slide W P) (slide W Q) = C J * (x K^25 * (y K+W)) := by
    rw [ho.source,h.source,slide,map_mul,map_mul,map_pow,subst_x,subst_y,subst_C]
  change Level (inward 4 1) (slide W P) 3 at hp
  change Level (inward 4 1) (slide W Q) 4 at hq
  have h₁ := compressed_bound (offset_high h.highQ ho) hq
  have h₂ := compressed_bound (offset_high h.highP ho) hp
  have h₃ := compressed_corner (h.corner ho).1 hp
  have hn := h.offset_ne hp
  norm_num only [Nat.cast_ofNat] at h₁ h₂ h₃ hw
  norm_num only [Level,inward_one,Nat.cast_ofNat] at hp hq
  have hi := jac_unpad hp hq ho he
  refine ⟨_,_,W,μ,h.jn,ho,hn,hw,hi,h₁,h₂,?_,?_,h₃⟩
  · exact h.q.cap ho hw hq (by decide) (by decide)
  · exact h.p.cap ho hw hp (by decide) (by decide)

end J2.Triple
