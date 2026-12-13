module

public import J2.Residue.Center

/-! # The change X = t^b, Y = t^a W and the differential dY -/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2.Residue

variable {K : Type*} [Field K] {P Q B V R : Plane K} {a b k l m N i : ℕ}

def zoom (a b : ℕ) := subst (x K^b) (x K^a * y K)

theorem slice_zoom (a b : ℕ) (P : Plane K) (j : ℕ) :
    slice (zoom a b P) j = Polynomial.X^(a*j)*Polynomial.expand K b (slice P j) := by
  have hs {ι : Type} (s : Finset ι) (f : ι → Plane K) :
      slice (∑ t ∈ s, f t) j = ∑ t ∈ s, slice (f t) j := by
    simp [slice,stripe]
  rw [P.as_sum,map_sum,hs,hs,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [monomial_pair,zoom,map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,
    mul_pow,← pow_mul,← pow_mul,slice_scale,slice_x_pow_mul,slice_x_pow_mul,
    slice_scale,slice_x_pow_mul,slice_y_pow]
  split
  · subst j
    rw [map_mul,map_mul,Polynomial.expand_C,map_pow,Polynomial.expand_X,map_one (Polynomial.expand K b),← pow_mul]; ring
  · simp

theorem entry_zoom (a : ℕ) (hb : 0 < b) (P : Plane K) (i j : ℕ) :
    entry (zoom a b P) (b*i+a*j) j = entry P i j := by
  rw [← slice_coeff,slice_zoom,Polynomial.coeff_X_pow_mul,mul_comm b,
    Polynomial.coeff_expand_mul hb,slice_coeff]

theorem low_zoom (h : Low R k) (a b : ℕ) : Low (zoom a b R) k := by
  exact low_iff.mpr fun j hj => by rw [slice_zoom,low_iff.mp h _ hj,map_zero,mul_zero]

theorem nonpos (P : Plane K) (a b : ℕ) : Bound (inward a b) P 0 := by
  intro d _
  rw [wt_inward,neg_nonpos]
  positivity

theorem zoom_eq (h : Bound (inward a b) P (-(m:ℤ))) :
    zoom a b P = x K^m*reindex (inward a b) (-(m:ℤ)) 1 P := by
  rw [P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have he := h d hd
  rw [wt_inward,neg_le_neg_iff] at he
  rw [reindex_monomial,monomial_pair,monomial_pair,idx_left,idx_right,zoom,
    map_mul,map_mul,map_pow,map_pow,subst_C,subst_x,subst_y,mul_pow,← pow_mul,← pow_mul,
    ← mul_assoc (x K ^ (b*d 0)),← pow_add]
  have hh : b*d 0+a*d 1 = m+(-(m:ℤ)-wt (inward a b) d).toNat := by
    rw [wt_inward,← Nat.cast_mul,← Nat.cast_mul]
    rw [← Nat.cast_mul,← Nat.cast_mul] at he
    omega
  rw [hh,pow_add]
  ring

theorem zoom_zero (P : Plane K) (a b : ℕ) :
    zoom a b P = reindex (inward a b) 0 1 P := by
  simpa using zoom_eq (m := 0) (by simpa using nonpos P a b)

theorem zoom_border (ha : 0 < a) (hb : 0 < b) (P : Plane K) :
    border (zoom a b P) = Polynomial.C ((border P).eval 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [zoom]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j ih =>
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl|rfl
    · change border (zoom a b (p*x K)) = Polynomial.C ((border (p*x K)).eval 0)
      simp [zoom,hb.ne']
    · change border (zoom a b (p*y K)) = Polynomial.C ((border (p*y K)).eval 0)
      simp [zoom,ha.ne']

theorem monic_zoom (h : MonicY B k) (hv : Bound (inward a b) B (-((a:ℤ)*k))) :
    MonicY (reindex (inward a b) (-((a:ℤ)*k)) 1 B) k := by
  rw [← Nat.cast_mul] at hv ⊢
  have he (j : ℕ) := slice_zoom a b B j
  simp only [zoom_eq hv,slice_x_pow_mul] at he
  have hn := pow_ne_zero (a*k) (Polynomial.X_ne_zero (R := K))
  constructor
  · apply horizontal_bound
    intro j hj
    exact mul_left_cancel₀ hn (by rw [he,h.bound.slice_zero hj,map_zero,mul_zero,mul_zero])
  · exact mul_left_cancel₀ hn (by rw [he,h.top,map_one])

theorem Piece.weights (h : Piece P Q B R k N) (hk : 0 < k)
    (he : border B = Polynomial.X^k) (hn : a*k ≤ b*N) :
    Bound (inward a b) P (-((a:ℤ)*k)) ↔ Bound (inward a b) B (-((a:ℤ)*k)) := by
  obtain ⟨V,_,Z,_,hc,hp,_⟩ := h.at_zero he hk
  have hw : Bound (inward a b) (x K^N*Z) (-((a:ℤ)*k)) := by
    refine (((bound_x _ _).pow _).mul (nonpos _ _ _)).mono ?_
    rw [inward_zero,mul_neg,mul_comm (N:ℤ),add_zero,neg_le_neg_iff]
    exact_mod_cast hn
  rw [hp]
  constructor
  · intro hh
    have ht := hh.sub hw
    rw [add_sub_cancel_right] at ht
    obtain ⟨r,hr⟩ := top_exists (inward a b) (show B ≠ 0 from fun hz =>
      h.monic.border_ne (by rw [hz,map_zero]))
    rw [← Polynomial.coeff_zero_eq_eval_zero,border_coeff] at hc
    have hv := top_of_mem (nonpos V a b) (mem_support_iff.mpr hc) (by simp [wt_inward])
    have := (hr.mul hv).le ht
    exact hr.bound.mono (by omega)
  · intro hb
    apply Bound.add _ hw
    simpa using hb.mul (nonpos V a b)

theorem Piece.zoom (h : Piece P Q B R k N) (hk : 0 < k)
    (he : border B = Polynomial.X^k) (ha : 0 < a) (hb : 0 < b)
    (hw : Bound (inward a b) P (-((a:ℤ)*k))) (hn : a*k+l ≤ b*N) :
    Piece (reindex (inward a b) (-((a:ℤ)*k)) 1 P) (Residue.zoom a b Q)
      (reindex (inward a b) (-((a:ℤ)*k)) 1 B) (Residue.zoom a b R) k l := by
  obtain ⟨V,H,Z,T,hc,hp,hq⟩ := h.at_zero he hk
  have hw' := (h.weights hk he (by omega : a*k ≤ b*N)).mp hw
  refine ⟨monic_zoom h.monic hw',low_zoom h.low _ _,Residue.zoom a b V,
    Residue.zoom a b H*x K^(a*k),x K^(b*N-(a*k+l))*Residue.zoom a b Z,
    x K^(b*N-l)*Residue.zoom a b T,?_,?_,?_⟩
  · rw [zoom_border ha hb]
    exact ⟨0,Polynomial.C (((border V).eval 0)⁻¹),by rw [zero_mul,zero_add,← map_mul,inv_mul_cancel₀ hc,map_one]⟩
  · rw [← Nat.cast_mul] at hw hw' ⊢
    apply mul_left_cancel₀ (pow_ne_zero (a*k) (X_ne_zero 0 : x K ≠ 0))
    rw [← zoom_eq hw,hp,map_add,map_mul,map_mul,map_pow,zoom_eq hw',
      show Residue.zoom a b (x K) = x K^b from subst_x _ _,← pow_mul]
    have ht : x K^(a*k)*x K^l*x K^(b*N-(a*k+l)) = x K^(b*N) := by
      rw [← pow_add,← pow_add,Nat.add_sub_cancel' hn]
    linear_combination -(Residue.zoom a b Z)*ht
  · rw [← Nat.cast_mul] at hw' ⊢
    rw [hq,map_add,map_add,map_mul,map_mul,map_mul,map_pow,zoom_eq hw',
      show Residue.zoom a b (x K) = x K^b from subst_x _ _,← pow_mul]
    have ht : x K^l*x K^(b*N-l) = x K^(b*N) := by
      rw [← pow_add,Nat.add_sub_cancel' (by omega)]
    linear_combination -(Residue.zoom a b T)*ht

end J2.Residue
