module

public import J2.Split360.Nine.Exchange

/-! # Cancelling a power of the parameter across an affine chart -/

@[expose] public section
noncomputable section
namespace J2.Split360.Nine
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {P Q R H U V T B W G F : Plane K} {z u v a b t w c e J : K}
    {f g p q r s d L M A D : K[X]} {m n i j k l N : ℕ}

theorem undo_translate (p : K[X]) (P : Plane K) :
    translateY (-p) (translateY p P)=P := by
  rw [translateY,translateY,subst_subst,subst_x,map_add,subst_y,subst_along,map_neg,
    ← sub_eq_add_neg,sub_add_cancel,subst_id]

theorem mix_scale (r s : K[X]) (P : Plane K) :
    mix r s P=scaleY r (translateY s P) := by
  rw [scaleY,translateY,subst_subst,subst_x,map_add,subst_y,subst_along];rfl

theorem pull (hr : r.eval 0 ≠ 0) (hd : x K^N ∣ mix r s P) : x K^N ∣ P := by
  have hc : IsCoprime X r := by simpa using coprime_linear hr
  rw [mix_scale] at hd
  have hu : x K^N ∣ translateY s P := by
    obtain ⟨W,hw⟩ := hd
    apply x_pow_dvd
    intro d h
    have hs := congrArg (fun Q => slice Q (d 1)) hw
    rw [slice_scaleY,slice_x_pow_mul] at hs
    have hh : X^N ∣ slice (translateY s P) (d 1) :=
      hc.pow.dvd_of_dvd_mul_left ⟨_,hs⟩
    by_contra! ht
    have he := X_pow_dvd_iff.mp hh _ ht
    rw [slice_coeff,entry,idx_eta] at he
    exact MvPolynomial.mem_support_iff.mp h he
  simpa [undo_translate,show translateY (-s) (x K)=x K from subst_x ..] using map_dvd (translateY (-s)) hu

theorem exchange_bound (h : Bound (dir 1 7) G 252)
    (ht : x K^216 ∣ zoom 6 1 (reindex (dir 1 7) 252 1 G)) :
    Bound (dir 1 1) G 36 := by
  intro d hd
  have hs := h d hd
  rw [wt_dir] at hs ⊢
  norm_num at hs ⊢
  by_contra! hn
  let n := 252-d 0-7*d 1
  have hh := x_dvd_entry ht (i:=1*n+6*d 1) (by dsimp [n];omega) (d 1)
  rw [entry_zoom _ (by decide : 0<1),
    h.dir_entry (by decide) (i:=d 0) (by dsimp [n];norm_num;omega),entry,idx_eta] at hh
  exact MvPolynomial.mem_support_iff.mp hd hh

theorem exchange_zoom (h : Bound (dir 1 7) G 252) (hl : Bound (dir 1 1) G 36) :
    zoom 6 1 (reindex (dir 1 7) 252 1 G)=x K^216*atInfinity 36 G := by
  rw [atInfinity,G.as_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have hs := h d hd
  have hr := hl d hd
  rw [wt_dir] at hs hr
  rw [reindex_term,reindex_term,wt_dir,wt_dir,zoom,map_mul,map_mul,map_pow,map_pow,
    subst_C,subst_x,subst_y,pow_one,mul_pow,← pow_mul,← mul_assoc (x K^_),← pow_add]
  have he : ((252:ℤ)-((d 0:ℤ)*1+d 1*7)).toNat+6*d 1=
      216+(↑(36:ℕ)-((d 0:ℤ)*1+d 1*1)).toNat := by omega
  rw [he,pow_add]
  ring

theorem chart_normalized (h : Normalized P b u F)
    (hp : Bound (dir 1 1) P ↑(216:ℕ)) (hf : Prefix b p f)
    (ht : Light.Deep 6 216 (translateY p (atInfinity 216 P))) :
    Bound (dir 1 1) (translateY f F) 36 ∧
    ∃ W, mix (revPair b^3) W (atInfinity 36 (translateY f F)) =
      along (revPair b^18)*(MvPolynomial.C u*last p 216 P) := by
  have hd : Bound (dir 1 7) (translateY f F) 252 :=
    h.bound.subst (bound_x _ _) ((bound_y _ _).add (along_degree hf.short 7))
  obtain ⟨W,hw⟩ := exchange h hp hf ht
  have hr : (revPair b^3).eval 0 ≠ 0 := by simp [revPair]
  have hb := exchange_bound hd (pull (s:=W) hr ⟨_,hw⟩)
  rw [exchange_zoom hd hb,map_mul,map_pow,show mix (revPair b^3) W (x K)=x K
    from subst_x ..] at hw
  exact ⟨hb,W,mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero 0)) hw⟩

end J2.Split360.Nine
