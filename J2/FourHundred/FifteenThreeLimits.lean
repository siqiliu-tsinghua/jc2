module

public import J2.FourHundred.FifteenThreeInvert
import J2.Single21.Corners

/-! # Transferring both supporting lines and their common vertex -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Cluster Poles
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ}

theorem Inverse.offset (h : Inverse f g L) : Offset (along g) 3 := by
  refine ⟨along_bound _,?_⟩
  intro d hd
  have ht := along_degree h.small 0 d hd
  rw [wt_dir] at ht
  rw [wt_axis]
  omega

theorem Panel.turned (h : Panel P m f L) {d : Exponent}
    (hd : d ∈ (J2.turn (↑(20*m:ℕ)) P).support) :
    d 0+5*d 1 ≤ 25*m ∧ 2*d 0+7*d 1 ≤ 41*m := by
  obtain ⟨s,hs,rfl⟩ := turn_hit hd
  have ha := h.slope s hs
  have hb := h.inner s hs
  have ht := h.total s hs
  rw [wt_inward] at ha hb
  rw [wt_ordinary,degree_pair] at ht
  rw [idx_left,idx_right,wt_ordinary,degree_pair]
  omega

theorem Reversed.slide_eq (h : Reversed P R m g) :
    zoom 4 1 (slide (along g) (J2.turn (↑(20*m:ℕ)) P)) = x K^(20*m)*R := by
  rw [← h,zoom,slide,subst_subst,pow_one,subst_x,map_add,subst_y,subst_along,add_comm]
  rfl

structure Limits (R : Plane K) (m : ℕ) : Prop where
  total : Bound (dir 1 1) R ↑(5*m:ℕ)
  inverse : Bound (dir 2 (-1)) R ↑m
  sharp : idx (2*m) (3*m) ∈ R.support

theorem Panel.limits {w : K[X]} (h : Panel P m f w) (a : Inverse f g L)
    (hr : Reversed P R m g) : Limits R m := by
  let D := J2.turn (↑(20*m:ℕ)) P
  have ha : Bound (dir 1 5) D ↑(25*m:ℕ) := by
    intro d hd
    rw [wt_dir]
    have := (h.turned hd).1
    omega
  have hb : Bound (dir 2 7) D ↑(41*m:ℕ) := by
    intro d hd
    rw [wt_dir]
    have := (h.turned hd).2
    omega
  have hc : Bound (dir 1 4) D ↑(22*m:ℕ) := by
    intro d hd
    rw [wt_dir]
    obtain ⟨hx,hy⟩ := h.turned hd
    omega
  have hh := a.offset
  have hs := hr.slide_eq
  have pad {d : Exponent} (hd : d ∈ R.support) :
      idx (d 0+20*m) (d 1) ∈ (zoom 4 1 (slide (along g) D)).support := by
    dsimp only [D]
    rw [hs]
    apply MvPolynomial.mem_support_iff.mpr
    change entry _ _ _ ≠ 0
    rw [entry_pad,entry,idx_eta]
    exact MvPolynomial.mem_support_iff.mp hd
  constructor
  · have ht := ha.subst (bound_x _ _) (hh.bound (by decide) (by decide))
    have hu : Bound (dir 1 1) (zoom 4 1 (slide (along g) D)) ↑(25*m:ℕ) := by
      rw [zoom,pow_one]
      exact ht.subst (bound_x _ _) ((((bound_x _ _).pow 4).mul (bound_y _ _)).mono (by decide))
    intro d hd
    have hw := hu _ (pad hd)
    rw [wt_dir,idx_left,idx_right] at hw
    rw [wt_dir]
    omega
  · have ht := hb.subst (bound_x _ _) (hh.bound (by decide) (by decide))
    have hu : Bound (dir 2 (-1)) (zoom 4 1 (slide (along g) D)) ↑(41*m:ℕ) := by
      rw [zoom,pow_one]
      exact ht.subst (bound_x _ _) ((((bound_x _ _).pow 4).mul (bound_y _ _)).mono (by decide))
    intro d hd
    have hw := hu _ (pad hd)
    rw [wt_dir,idx_left,idx_right] at hw
    rw [wt_dir]
    omega
  · have e := h.corner
    rw [h.slope.focus_read (q:=10*m) (by decide) (by ring)] at e
    have hu : idx (10*m) (3*m) ∈ D.support :=
      Single21.turn_mem_of h.total (j:=7*m) (by omega) (MvPolynomial.mem_support_iff.mpr e)
    have hv : entry (slide (along g) D) (10*m) (3*m) ≠ 0 :=
      MvPolynomial.mem_support_iff.mp ((Single21.retained hh hc (by
        rw [wt_dir,idx_left,idx_right]; omega)).mpr hu)
    rw [← entry_zoom 4 (by decide : 0 < 1),show 1*(10*m)+4*(3*m) = 2*m+20*m by omega,
      show zoom 4 1 (slide (along g) D) = _ from hs,entry_pad] at hv
    exact MvPolynomial.mem_support_iff.mpr hv

end J2.FourHundred.FifteenThree
