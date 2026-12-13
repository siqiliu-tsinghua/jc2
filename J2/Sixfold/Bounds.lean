module

public import J2.Sixfold.Shift
public import J2.Approx.Weight

/-! # Composing the successive weighted substitutions at a sixfold root -/

@[expose] public section
noncomputable section
namespace J2.Sixfold
open MvPolynomial Residue OneForty

variable {K : Type*} [Field K] {P Q U : Plane K} {a b r s e n m : ℕ} {t u : K}

theorem compose (h : zoom a b P = x K^n * Q) (r s : ℕ) :
    zoom (s*a+r) (s*b) P = x K^(s*n) * zoom r s Q := by
  have hh := congrArg (zoom r s (K := K)) h
  rw [map_mul,map_pow,zoom,subst_x,← pow_mul] at hh
  refine Eq.trans ?_ hh
  simp only [zoom,subst_subst,map_mul,map_pow,subst_x,subst_y,← pow_mul,
    ← mul_assoc,← pow_add]

theorem weight (h : x K^n ∣ zoom a b P) (hb : 0 < b) :
    Bound (inward a b) P (-(n:ℤ)) := by
  intro d hd
  rw [wt_inward,neg_le_neg_iff,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_add,Nat.cast_le]
  by_contra! hn
  have hh := x_dvd_entry h hn (d 1)
  rw [entry_zoom _ hb,entry,idx_eta] at hh
  exact mem_support_iff.mp hd hh

theorem combine (h : zoom a b P = x K^n * Q)
    (hw : Bound (inward r s) Q (-((r:ℤ)*m))) (hb : 0 < b) (hs : 0 < s) :
    Bound (inward (↑(s*a+r:ℕ)) (↑(s*b:ℕ))) P (-(↑(s*n+r*m:ℕ):ℤ)) := by
  rw [← Nat.cast_mul] at hw
  apply weight _ (Nat.mul_pos hs hb)
  rw [compose h r s, zoom_eq hw,← mul_assoc,← pow_add]
  exact dvd_mul_right _ _

def Late (P : Plane K) (e : ℕ) := Bound (inward 5 2) P (-(↑(27*e:ℕ):ℤ))

def First (P : Plane K) (e : ℕ) := Late P e ∧
  ∃ (S : Plane K) (c : K), c ≠ 0 ∧ zoom 2 1 P = x K^(11*e)*S ∧
    border S = Polynomial.C c*Polynomial.X^(e*5)

theorem start_first (h : Bound (inward 1 1) P (-((1:ℤ)*(e*6:ℕ)))) (t u : K) :
    zoom 1 1 (near 0 t u P) =
      x K^(e*6)*subst (x K) (shiftY 1 u) (child 1 1 e t P) := by
  have he : zoom 1 1 (near 0 t u P) =
      subst (x K) (shiftY 1 u) (center t (zoom 1 1 P)) := by
    simp only [zoom,near,center,shiftY,subst_subst,map_add,map_mul,map_pow,
      subst_x,subst_y,subst_C,map_zero]
    congr 2
    ring
  rw [he]
  have h' : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) P (-(↑(e*6:ℕ):ℤ)) := by simpa using h
  rw [zoom_eq h',center,map_mul,map_pow,subst_x,map_mul,map_pow,subst_x]
  simp [child,centerFace]

theorem first (h : Bound (inward 1 1) P (-((1:ℤ)*(e*6:ℕ))))
    (hs : Starts (subst (x K) (shiftY 1 u) (child 1 1 e t P)) (e*5))
    (ht : Bound (inward (↑(3:ℕ)) (↑(2:ℕ))) (subst (x K) (shiftY 1 u) (child 1 1 e t P))
      (-((↑(3:ℕ):ℤ)*(e*5:ℕ)))) : First (near 0 t u P) e := by
  have he := start_first h t u
  have hb := combine he ht (by decide) (by decide)
  refine ⟨by rw [show 2*(e*6)+3*(e*5) = 27*e by omega] at hb; exact hb,?_⟩
  obtain ⟨c,hc,hm⟩ := hs.mono_before ht (by decide : 0 < 1) (by decide : 1*2 < 1*3)
  have hw : Bound (inward (↑(1:ℕ)) (↑(1:ℕ))) (subst (x K) (shiftY 1 u) (child 1 1 e t P))
      (-(↑(e*5:ℕ):ℤ)) := by
    intro d hd
    have hh := ht _ hd
    rw [wt_inward] at hh ⊢
    omega
  have hh := compose he 1 1
  rw [zoom_eq hw,← mul_assoc,← pow_add,show 1*(e*6)+e*5 = 11*e by omega] at hh
  refine ⟨_,c,hc,hh,?_⟩
  rw [hw.border_reindex]
  change col _ = _
  rw [front,Nat.cast_one,one_mul] at hm
  simpa using congrArg col hm

def Second (P : Plane K) (e : ℕ) := Late P e ∧
  Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) P (-(↑(2*(e*6):ℕ):ℤ))

theorem second (h : Bound (inward (↑(2:ℕ)) (↑(1:ℕ))) P (-((↑(2:ℕ):ℤ)*(e*6:ℕ))))
    (ht : Bound (inward (↑(1:ℕ)) (↑(2:ℕ))) (child 2 1 e u P) (-((↑(1:ℕ):ℤ)*(e*3:ℕ)))) :
    Second (near 0 0 u P) e := by
  have he : zoom 2 1 (near 0 0 u P) = x K^(2*(e*6))*child 2 1 e u P := by
    have he' : zoom 2 1 (near 0 0 u P) = center u (zoom 2 1 P) := by
      simp only [zoom,near,center,subst_subst,map_add,map_mul,map_pow,subst_x,subst_y,subst_C,map_zero]
      congr 2
      ring
    rw [he']
    rw [← Nat.cast_mul] at h
    rw [zoom_eq h,center,map_mul,map_pow,subst_x]
    simp [child,centerFace]
  have hb := combine he ht (by decide) (by decide)
  rw [show 2*(2*(e*6))+1*(e*3) = 27*e by omega] at hb
  exact ⟨hb,weight ⟨_,he⟩ (by decide)⟩

def Third (P : Plane K) (e : ℕ) := Late P e ∧
  Bound (inward 11 5) P (-(↑(66*e:ℕ):ℤ)) ∧
  Starts (reindex (inward 11 5) (-(↑(66*e:ℕ):ℤ)) 1 P) e

theorem third (h : Bound (inward (↑(11:ℕ)) (↑(5:ℕ))) P (-((↑(11:ℕ):ℤ)*(e*6:ℕ))))
    (hs : Starts (child 11 5 e 0 P) (e*1))
    (ht : Bound (inward (↑(3:ℕ)) (↑(2:ℕ))) (child 11 5 e 0 P) (-((↑(3:ℕ):ℤ)*(e*1:ℕ)))) :
    Third P e := by
  have he : zoom 11 5 P = x K^(11*(e*6))*child 11 5 e 0 P := by
    rw [← Nat.cast_mul] at h
    rw [zoom_eq h]
    simp [child,centerFace]
  have hb := combine he ht (by decide) (by decide)
  refine ⟨?_,by rw [show 66*e = 11*(e*6) by omega,Nat.cast_mul]; exact h,?_⟩
  · intro d hd
    have hh := hb _ hd
    rw [wt_inward] at hh ⊢
    omega
  · rw [show 66*e = 11*(e*6) by omega,Nat.cast_mul]
    simpa [child,centerFace] using hs

end J2.Sixfold
