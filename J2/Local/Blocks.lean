module

public import J2.Local.Right

/-!
# Integral support bounds from a block of roots on the diagonal

Suppose the total degree is m, the exterior degree E is less than m,
and every upper root has multiplicity divisible by m-E. A root on
the homogeneous face of multiplicity p(m-E), placed at zero, confines
the whole support to p i + (p-1) j ≤ p E.
-/

@[expose] public section
noncomputable section
namespace J2
open MvPolynomial

variable {K : Type*} [Field K] {P Q : Plane K} {w : Weight}
  {E F A u t : ℤ} {m d p : ℕ}

def Blocks (P : Plane K) (E : ℤ) (d : ℕ) : Prop :=
  ∀ ⦃w A⦄, 0 < w 1 → w 0 ≠ 0 → w 0*E < A → Top w P A →
    ∀ z : K, d ∣ (faceCol w A P).rootMultiplicity z

def dropWeight (p : ℕ) := dir p ((p:ℤ)-1)

theorem wt_drop (p : ℕ) (s : Exponent) :
    wt (dropWeight p) s = p*((s 0:ℤ)+s 1)-s 1 := by
  rw [dropWeight,wt_dir]
  ring

theorem faceCol_drop_gaps (ht : 0 < t) (hx : p*t < w 0) (hy : w 1 = w 0-t)
    (A : ℤ) (P : Plane K) : Gaps (p+1) (faceCol w A P) := by
  intro i j hi hj hij
  obtain ⟨x,hx',he⟩ := profile_hit (i := 1) hi
  obtain ⟨y,hy',hf⟩ := profile_hit (i := 1) hj
  have h₁ := (mem_face_iff.mp hx').2
  have h₂ := (mem_face_iff.mp hy').2
  rw [wt_pair,he,hy] at h₁
  rw [wt_pair,hf,hy] at h₂
  have hp : 0 < w 0 := lt_of_le_of_lt (by positivity) hx
  have h₃ : ((y 0:ℤ)+j-(x 0+i))*w 0 = ((j:ℤ)-i)*t := by linear_combination h₂-h₁
  have h₄ : 0 < (y 0:ℤ)+j-(x 0+i) :=
    pos_of_mul_pos_left (h₃.symm ▸ mul_pos (by omega : (0:ℤ) < (j:ℤ)-i) ht) hp.le
  have h₅ := mul_le_mul_of_nonneg_right (show 1 ≤ (y 0:ℤ)+j-(x 0+i) by omega) hp.le
  rw [one_mul,h₃] at h₅
  have := lt_of_mul_lt_mul_right (hx.trans_le h₅) ht.le
  omega

theorem Top.drop_face (hp : Top (dir 1 1) P m)
    (he : E+d = m) (hr : (faceCol (dir 1 1) m P).rootMultiplicity 0 = p*d) :
    Top (dropWeight p) (face (dir 1 1) m P) (p*E) := by
  have hn := hp.faceCol_ne (by decide)
  rw [row_order_zero] at hr
  obtain ⟨s,hs,hy⟩ := profile_hit (i := 1) (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn)
  change s 1 = (faceCol (dir 1 1) m P).natTrailingDegree at hy
  have hw := (mem_face_iff.mp hs).2
  rw [wt_dir,mul_one,mul_one] at hw
  refine top_of_mem ?_ hs ?_
  · intro v hv
    have ht := (mem_face_iff.mp hv).2
    rw [wt_dir,mul_one,mul_one] at ht
    have hh : (faceCol (dir 1 1) m P).coeff (v 1) ≠ 0 :=
      profile_mem (homogeneous_face _ _ _) (by decide : (1:Fin 2) ≠ 0) (by decide) hv
    have h₁ := Polynomial.natTrailingDegree_le_of_ne_zero hh
    rw [hr] at h₁
    rw [wt_drop,ht,← he]
    have h₂ := Int.ofNat_le.mpr h₁
    rw [Nat.cast_mul] at h₂
    linear_combination h₂
  · rw [wt_drop,hw,← he,hy,hr,Nat.cast_mul]
    ring

theorem Blocks.confine [CharZero K] [IsAlgClosed K] (h : Blocks P E d)
    (hp : Top (dir 1 1) P m) (he : E+d = m) (hd : 0 < d) (hp' : 0 < p)
    (hr : (faceCol (dir 1 1) m P).rootMultiplicity 0 = p*d) :
    Bound (dropWeight p) P (p*E) := by
  have hc := hp.drop_face he hr
  by_contra hn
  obtain ⟨u,t,hu,ht,hb,s,hs,hl⟩ := hp.bound.next hc.bound hn
  let v := blend (dir 1 1) (dropWeight p) u t
  let L := u*m + t*(p*E)
  have hx : v 0 = u + (p:ℤ)*t := by simp [v,blend,dropWeight]; ring
  have hy : v 1 = v 0 - t := by rw [hx]; simp [v,blend,dropWeight]; ring
  have h₀ : 0 < v 0 := by rw [hx]; positivity
  have h₁ : 0 < v 1 := by
    have := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ p by omega) ht.le
    omega
  have ha : v 0*E < L := by
    rw [hx]
    unfold L
    have hlt := mul_lt_mul_of_pos_left (show E < (m:ℤ) by omega) hu
    linear_combination hlt
  have hv : Top v P L := hc.to_blend hb
  have hy₀ (x : Exponent) (hm : x ∈ (face v L P).support) :
      (x 1:ℤ) ≤ p*d ∧ (p*E < wt (dropWeight p) x → (x 1:ℤ) < p*d) := by
    obtain ⟨hm',hw⟩ := mem_face_iff.mp hm
    have hh := hp.bound _ hm'
    have h₃ : p*E ≤ wt (dropWeight p) x := by
      apply le_of_mul_le_mul_left _ ht
      unfold v L at hw
      rw [wt_blend] at hw
      linear_combination hw.symm + u*hh
    rw [wt_dir,mul_one,mul_one,← he] at hh
    rw [wt_drop] at h₃ ⊢
    constructor
    · linear_combination (p:ℤ)*hh + h₃
    · intro hlt
      linear_combination (p:ℤ)*hh + hlt
  have hn' := hv.faceCol_ne h₀.ne'
  have hd' : (faceCol v L P).natDegree = p*d := by
    obtain ⟨x,hx',hxe,hxy⟩ := hv.faceCol_term h₀.ne'
    obtain ⟨y,hy',hye⟩ := hc.realized
    obtain ⟨hy'',hyt⟩ := mem_face_iff.mp hy'
    have hym : wt v y = L := by unfold v L; rw [wt_blend,hyt,hye]
    have hly := hv.faceCol_order h₀.ne' hy'' hym
    have hh := (hy₀ _ (mem_face_iff.mpr ⟨hx',hxe⟩)).1
    rw [wt_dir,mul_one,mul_one] at hyt
    rw [wt_drop,hyt,← he] at hye
    have hyq : (y 1:ℤ) = p*d := by linear_combination -hye
    rw [hxy] at hh
    rw [← Nat.cast_mul] at hyq hh
    omega
  have hlt : (faceCol v L P).rootMultiplicity 0 < (faceCol v L P).natDegree := by
    rw [row_order_zero,hd']
    have hh : (faceCol v L P).coeff (s 1) ≠ 0 := profile_mem (homogeneous_face _ _ _)
      (by decide : (1:Fin 2) ≠ 0) h₀.ne' hs
    apply (Polynomial.natTrailingDegree_le_of_ne_zero hh).trans_lt
    exact_mod_cast (hy₀ _ hs).2 hl
  obtain ⟨z,_,hz,hs'⟩ := (faceCol_drop_gaps (p := p) ht (by omega : p*t < v 0)
    hy L P).order_at_zero hn' hlt
  have hdv := Nat.le_of_dvd hz (h h₁ h₀.ne' ha hv z)
  have := Nat.mul_le_mul_left (p+1) hdv
  rw [Nat.add_mul,one_mul] at this
  omega

end J2
