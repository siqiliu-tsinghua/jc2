module

public import J2.Split360.Nine.Separation

/-! # Ramified passage through a unit affine change -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem zoom_along (p : K[X]) (m n : ℕ) :
    zoom m n (along p) = along (expand K n p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | monomial i c => simp [← C_mul_X_pow_eq_monomial,zoom]

theorem mix_zoom (hn : 2 ≤ n) (hs : s.eval 0=0) (r : K[X]) :
    ∃ d : K[X], d.eval 0=0 ∧ ∀ P : Plane K, zoom 1 n (mix r s P)=
      mix (expand K n r) d (zoom 1 n P) := by
  obtain ⟨q,hq⟩ := (X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,hs]) : X ∣ s)
  let d := X^(n-1)*expand K n q
  have he : expand K n s=X*d := by
    rw [hq,map_mul,expand_X,show X*d=X*X^(n-1)*expand K n q from (mul_assoc ..).symm,
      ← pow_succ',Nat.sub_add_cancel (by omega)]
  refine ⟨d,by simp [d,zero_pow (by omega : n-1≠0)],?_⟩
  intro P
  have ht := zoom_along r 1 n
  have hu := zoom_along s 1 n
  rw [he,map_mul,along_X,zoom,pow_one] at hu
  rw [zoom,pow_one] at ht
  rw [zoom,pow_one,mix,mix,subst_subst,subst_subst,subst_x,map_add,map_mul,ht,hu,
    subst_y,map_pow,subst_x,map_mul (subst _ _),subst_x,subst_y]
  ring_nf

theorem zoom_inward (hn : 0<n) (h : x K^m ∣ zoom 1 n P) : Bound (inward 1 n) P (-(m:ℤ)) := by
  intro d hd
  rw [wt_inward]
  by_contra! hh
  have he := x_dvd_entry h (i:=n*d 0+1*d 1) (by
    rw [← Nat.cast_mul] at hh;omega) (d 1)
  rw [entry_zoom _ hn,entry,idx_eta] at he
  exact MvPolynomial.mem_support_iff.mp hd he

structure Transition (P U B W : Plane K) (r s : K[X]) (t : K) (N : ℕ) : Prop where
  unit : t ≠ 0
  scale : r.eval 0=t
  offset : s.eval 0=0
  source : (border B).eval 0 ≠ 0
  target : (border W).eval 0 ≠ 0
  equal : x K^N ∣ mix r s P*B-U*W

structure Aligned (P U : Plane K) (t : K) (N : ℕ) : Prop where
  change : ∃ B W r s, Transition P U B W r s t N ∧
    border B=C ((border B).eval 0) ∧ border W=C ((border W).eval 0)

theorem Transition.zoomed (h : Transition P U B W r s t N)
    (hn : 2 ≤ n) (hm : m ≤ n*N) (hu : zoom 1 n U=x K^m*V) :
    ∃ Q, zoom 1 n P=x K^m*Q ∧ Aligned Q V t (n*N-m) := by
  obtain ⟨d,hd,he⟩ := mix_zoom hn h.offset r
  have hr : (expand K n r).eval 0=t := by
    rw [expand_eval,zero_pow (by omega : n≠0),h.scale]
  have hi := map_dvd (zoom 1 n) h.equal
  rw [map_pow,show zoom 1 n (x K)=x K^n from subst_x ..,← pow_mul,map_sub,map_mul,map_mul,
    he,hu] at hi
  have hc : x K^m ∣ mix (expand K n r) d (zoom 1 n P)*zoom 1 n B := by
    have hz := (pow_dvd_pow _ hm).trans hi
    simpa only [sub_add_cancel] using dvd_add hz
      (dvd_mul_of_dvd_left (dvd_mul_right (x K^m) V) (zoom 1 n W))
  have hb := zoom_border (by decide : 0<1) (by omega : 0<n) B
  have hw := zoom_border (by decide : 0<1) (by omega : 0<n) W
  obtain ⟨Q,hq⟩ := pull (hr.symm ▸ h.unit : (expand K n r).eval 0 ≠ 0)
    (x_pow_cancel_left (by rw [hb];exact C_ne_zero.mpr h.source) hc)
  refine ⟨Q,hq,⟨zoom 1 n B,zoom 1 n W,_,d,⟨h.unit,hr,hd,?_,?_,?_⟩,?_,?_⟩⟩
  · rw [hb,eval_C];exact h.source
  · rw [hw,eval_C];exact h.target
  · rw [hq,map_mul,map_pow,show mix (expand K n r) d (x K)=x K from subst_x ..,
      mul_assoc,mul_assoc (x K^m) V,← mul_sub] at hi
    rw [show x K^(n*N)=x K^m*x K^(n*N-m) by rw [← pow_add,Nat.add_sub_of_le hm]] at hi
    exact (mul_dvd_mul_iff_left (pow_ne_zero m (MvPolynomial.X_ne_zero 0))).mp hi
  · rw [hb,eval_C]
  · rw [hw,eval_C]

end J2.Split360.Nine
