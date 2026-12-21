module

public import J2.Pair400.Unsplit

/-! # 无穷远的第三个权与共同的八阶中心 -/

@[expose] public section
noncomputable section
namespace J2.Pair400
open Polynomial Residue Poles
open scoped Classical

variable {K : Type*} [Field K] {P Q U V R S T H : Plane K}
    {a b c d e t z w J : K} {f g p q : K[X]} {i j m n l r s k : ℕ}

open MvPolynomial Light

theorem deepen [CharZero K] (hW : Starts (center z P) k) (hk : 0 < k) (hl : 0 < l)
    (h : ∀ (p : K[X]) (a b : ℕ), p.eval 0 = z → 0 < a → 0 < b → a*k < b*(l*k) →
      Bound (inward a b) (translateY p P) (-((a:ℤ)*k)) →
      (col (front (translateY p P) k a b)).natDegree = k →
      ∃ w : K, (col (front (translateY p P) k a b)).rootMultiplicity w = k) :
    ∃ p : K[X], p.eval 0 = z ∧ Deep l (l*k) (translateY p P) := by
  suffices ∀ {U : Plane K} {i : ℕ}, Starts U k →
      Shifts 1 1 l k (center z P) (center z P) U U →
      (∀ a b : ℕ, 0 < a → 0 < b → Wide (front U k a b) → b*i < a) →
      ∃ p : Polynomial K, p.eval 0 = z ∧ Deep l (l*k) (subst (x K) (y K+along p) P) from
    this (i := 0) hW .refl (by simp; intros; assumption)
  intro U i hu path hv
  induction hd : l-i using Nat.strong_induction_on generalizing U i with
  | h d ih =>
    obtain ⟨a,b,ha,hb,hle,hw,hr⟩ := slope hu hk (Nat.mul_pos hl hk)
    obtain ⟨p,hp0,hp'⟩ := Light.arc path
    rcases hle.eq_or_lt with heq|hlt
    · refine ⟨p,hp0,?_⟩
      rw [← hp']
      have he' : a = b*l := Nat.eq_of_mul_eq_mul_right hk (by rwa [mul_assoc])
      have hw' := weaken (u := l) (v := 1) hw hb (by rw [one_mul,mul_comm,he'])
      rw [Nat.cast_one,← Nat.cast_mul] at hw'
      exact hw'
    obtain ⟨hco,hwide⟩ := hr hlt
    have ht : Split U U (front U k a b) 1 1 k a b := by
      refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hu.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    obtain ⟨w,hfull⟩ : ∃ w : K, (col (front U k a b)).rootMultiplicity w = k := by
      have hd' := ht.degree hb
      rw [hp'] at hw hd' ⊢
      exact h p a b hp0 ha hb hlt hw hd'
    obtain rfl := ht.integer hb hco hk hfull
    rw [one_mul] at hlt
    have ha' := Nat.lt_of_mul_lt_mul_right hlt
    have tt : Tie U U 1 1 k a 1 :=
      ⟨ha,hb,hco,by simpa only [one_mul] using hw,by simpa only [one_mul] using hw,
        Or.inl (by simpa only [one_mul] using hwide)⟩
    have hw' := hu.shift (show border (shiftY a w) = Polynomial.X by simp [shiftY,ha.ne'])
    have h₁ := hv a 1 ha hb hwide
    refine ih (l-a) (by omega) hw' (path.push tt ha' ht hfull) (i := a) ?_ rfl
    intro a' b' ha'' hb'' hh'
    obtain ⟨hb',hh⟩ := shiftY_front hw w
    exact hh'.after ha'' hb'' hb' (hh.symm ▸ ht.translate hfull)


variable [CharZero K] [IsAlgClosed K]

theorem Outward.both (h : Outward P Q J) (hp : Bound (dir 1 4) P 255)
    (ht : Tall P 15 4 f) (hq : Layer 0 1 20 Q 20 g) :
    Bound (dir 1 4) Q 340 ∧ ∃ p : K[X],
      Deep 8 240 (translateY p (reindex (dir 1 4) 255 1 P)) ∧
      Deep 8 320 (translateY p (reindex (dir 1 4) 340 1 Q)) := by
  have hd : wt (dir 1 4) (idx 135 30) = 255 := by norm_num [wt_idx]
  have hw := top_of_mem hp h.point hd
  have hq' : Bound (dir 1 4) Q 340 := by
    obtain ⟨B,hB⟩ := top_exists (dir 1 4) hq.top.nonzero
    have hh := (ht.outer hq h.nz (by decide) h.source).1 (by decide) (by decide) hw hB
    simp at hh
    exact hB.bound.mono (by omega)
  refine ⟨hq',?_⟩
  let W := reindex (dir 1 4) 255 1 P
  let Z := reindex (dir 1 4) 340 1 Q
  have he : localJac 240 320 W Z = MvPolynomial.C (-J)*x K^560 := by
    have he := outside hp hq' h.source
    norm_num at he
    rwa [map_neg,neg_mul]
  have hs (p : K[X]) : localJac 240 320 (translateY p W) (translateY p Z) =
      MvPolynomial.C (-J)*x K^560 := by simp [translateY,localJac_subst_y,he,along_dy,y]
  have hD : (border W).natDegree = 30 := by
    rw [show border W = faceCol (dir 1 4) 255 P from hp.border_reindex 1,← hd]
    exact corner_deg h.point h.top (by decide) (by unfold CornerBound; rwa [hd])
  obtain ⟨z,hz⟩ := full_border he (neg_ne_zero.mpr h.nz) hD
  rw [show border W = faceCol (dir 1 4) 255 P from hp.border_reindex 1] at hz
  have hW : Starts (center z W) 30 := by
    rw [← hz]
    let v : Arc K 4 := ⟨1,1,1,y K+MvPolynomial.C z,z,by decide,by decide,by decide,
      by simp,by simp [y]⟩
    exact v.starts hw
  obtain ⟨p,hp0,hp'⟩ := deepen hW (by decide) (l := 8) (by decide) (by
    intro p a b hp0 ha hb hu hb' hd'
    apply full_inner ha hb hu hb' (hs p) (neg_ne_zero.mpr h.nz) hd'
    let v : Arc K 4 := ⟨1,a,b,y K+along p,z,by decide,by exact_mod_cast ha,by exact_mod_cast hb,
      by simp [border_along,hp0],by simp [along_dy,y]⟩
    have hv := Arc.focus (v := v) (E := 15) hw (by change (1:ℤ)*15 < 255; decide) (by decide) hz hb' (by
      change 0 < (b:ℤ)*(255-1*15)-a*30
      omega)
    exact hv.orders_at ht hq h.nz (by decide) h.source (by decide) (by change (4:ℤ) ≤ 1*4; decide))
  refine ⟨p,hp',?_⟩
  have hs' : Starts (translateY p W) 30 := by
    rw [← hz]
    let v : Arc K 4 := ⟨1,1,1,y K+along p,z,by decide,by decide,by decide,
      by simp [border_along,hp0],by simp [along_dy,y]⟩
    exact v.starts hw
  exact Arc.counterpart_at hs' (by decide) (l := 8) (by decide) (by decide) (hs p)
    (by decide) (neg_ne_zero.mpr h.nz) hp'

theorem Outward.obtain_outer (h : Outward P Q J) (hp : Bound (dir 1 6) P 315)
    (ht : Tall P 15 4 (border P)) (hq : border Q ≠ 0) :
    ∃ b p : K[X], b.eval 0 = 0 ∧
      Bound (dir 1 4) (translateY b P) 255 ∧
      Bound (dir 1 4) (translateY b Q) 340 ∧
      Deep 8 240 (translateY p (reindex (dir 1 4) 255 1 (translateY b P))) ∧
      Deep 8 320 (translateY p (reindex (dir 1 4) 340 1 (translateY b Q))) := by
  obtain ⟨b,hb,hb'⟩ := h.lower_two hp
  have ht' : Tall (translateY b P) 15 4 (border P) :=
    ⟨ht.pos,ht.defect,layer_border (translateY_border hb P) (ht.first.ne (by decide)) 15,
      ht.mixed,ht.height⟩
  obtain ⟨hQ,p,hp',hq'⟩ := (h.move b).both hb' ht' (layer_border (translateY_border hb Q) hq 20)
  exact ⟨b,p,hb,hb',hQ,hp',hq'⟩

end J2.Pair400
