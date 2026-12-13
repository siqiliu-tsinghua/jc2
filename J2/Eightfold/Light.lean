module

public import J2.NinetyNine.EightFourth

/-! # At a simple root, the leading quadratic remainder has order seven

The change which made the cubic monic introduces denominators.  Keeping
the four divisibilities before depressing the cubic rules out a loss
of even one power of a simple factor.
-/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Light
open Polynomial

variable {K : Type*} [Field K] [CharZero K]
  {A B U G t D : Polynomial K} {z : K}

structure Cuts (D G A B U t : Polynomial K) : Prop where
  fourth : D^2 ∣ 15*G^2+2*A
  third : D^4 ∣ 20*G^3+8*A*G+2*B
  second : D^6 ∣ 15*G^4+12*A*G^2+6*B*G+A^2+2*U
  zero : D^10 ∣ (G^3+A*G+B)^2+U*(2*G^2+2*t*G+A-t^2)

theorem two_rows {g a : K} (h : 20*g^3+8*a*g = 0)
    (k : 30*g^4+24*a*g^2+5*a^2 = 0) : g = 0 ∧ a = 0 := by
  have hg : g = 0 := by
    by_contra hn
    have he : 5*g^2+2*a = 0 := by
      apply mul_left_cancel₀ (show 4*g ≠ 0 by simp [hn])
      linear_combination h
    have hz : g^4 = 0 := by
      linear_combination 4/5*k-(23/5*g^2+2*a)*he
    exact pow_ne_zero _ hn hz
  rw [hg] at k
  exact ⟨hg,by simpa using k⟩

theorem start (h : Cuts (X-C z) G A B U t) (hb : (X-C z)^4 ∣ B) :
    (X-C z) ∣ G ∧ (X-C z)^2 ∣ A := by
  obtain ⟨p,hp⟩ := h.fourth
  obtain ⟨q,hq⟩ := h.third
  obtain ⟨b,hb⟩ := hb
  have eg := congrArg (eval z) hp
  have eq := congrArg (eval z) hq
  rw [hb] at eq
  norm_num [eval_add,eval_mul,eval_pow,eval_ofNat] at eg eq
  have hg : G.eval z = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 3)
    linear_combination (4*G.eval z*eg-eq)/40
  obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr (show G.IsRoot z from hg)
  refine ⟨⟨g,hg⟩,C (2:K)⁻¹*(p-15*g^2),?_⟩
  rw [hg] at hp
  have h₂ : C (2:K)⁻¹*2 = (1:Polynomial K) := by
    rw [← map_ofNat (C : K →+* Polynomial K),← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  linear_combination C (2:K)⁻¹*hp-A*h₂

theorem further (h : Cuts (X-C z) G A B U t) (hb : (X-C z)^4 ∣ B)
    (hu : (X-C z)^8 ∣ 4*U-3*A^2) :
    (X-C z)^2 ∣ G ∧ (X-C z)^3 ∣ A := by
  obtain ⟨⟨g,hg⟩,⟨a,ha⟩⟩ := start h hb
  obtain ⟨b,hb⟩ := hb
  obtain ⟨u,hu⟩ := hu
  obtain ⟨p,hp⟩ := h.third
  obtain ⟨q,hq⟩ := h.second
  rw [ha,hg,hb] at hp hq
  rw [ha] at hu
  let D := X-C z
  have hn : D ≠ 0 := X_sub_C_ne_zero _
  have e₃ : 20*g^3+8*a*g = D*(p-2*b) := by
    apply mul_left_cancel₀ (pow_ne_zero 3 hn)
    unfold D
    linear_combination hp
  have e₂ : 30*g^4+24*a*g^2+5*a^2 = D*(2*D*q-12*b*g-D^3*u) := by
    apply mul_left_cancel₀ (pow_ne_zero 4 hn)
    unfold D
    linear_combination 2*hq-hu
  have ev₃ := congrArg (eval z) e₃
  have ev₂ := congrArg (eval z) e₂
  norm_num [D,eval_add,eval_mul,eval_pow,eval_ofNat] at ev₃ ev₂
  obtain ⟨eg,ea⟩ := two_rows ev₃ ev₂
  obtain ⟨g',eg⟩ := dvd_iff_isRoot.mpr (show g.IsRoot z from eg)
  obtain ⟨a',ea⟩ := dvd_iff_isRoot.mpr (show a.IsRoot z from ea)
  exact ⟨⟨g',by rw [hg,eg]; ring⟩,⟨a',by rw [ha,ea]; ring⟩⟩

theorem eighth (h : Cuts (X-C z) G A B U t) (ht : (X-C z)^4 ∣ t)
    (he : t^3+A*t+B = 0) (hu : (X-C z)^8 ∣ 4*U-3*A^2) :
    (X-C z)^8 ∣ U := by
  let D := X-C z
  have hn : D ≠ 0 := X_sub_C_ne_zero _
  have hb : D^4 ∣ B := by
    rw [show B = t*(-t^2-A) by linear_combination he]
    exact dvd_mul_of_dvd_left ht _
  obtain ⟨⟨g,hg⟩,⟨a,ha⟩⟩ := further h hb hu
  obtain ⟨v,hv⟩ := ht
  obtain ⟨u,hu⟩ := hu
  rw [hv,ha] at he
  obtain ⟨b,hb'⟩ : D^7 ∣ B :=
    ⟨-D^5*v^3-a*v,by unfold D; linear_combination he⟩
  rw [ha] at hu
  have h₄ : C (4:K)⁻¹*4 = (1:Polynomial K) := by
    rw [← map_ofNat (C : K →+* Polynomial K),← map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  obtain ⟨w,hw⟩ : D^6 ∣ U :=
    ⟨C (4:K)⁻¹*(3*a^2+D^2*u),by unfold D; linear_combination C (4:K)⁻¹*hu-U*h₄⟩
  obtain ⟨q,hq⟩ := h.zero
  have ew : 4*w-3*a^2 = D^2*u := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hn)
    rw [hw] at hu
    unfold D at *
    linear_combination hu
  have eq : w*a = D*(q-(D*g^3+a*g+D^2*b)^2-w*(2*g^2+2*D^2*v*g-D^4*v^2)) := by
    apply mul_left_cancel₀ (pow_ne_zero 9 hn)
    rw [hg,ha,hb',hw,hv] at hq
    unfold D at *
    linear_combination hq
  have ew' := congrArg (eval z) ew
  have eq' := congrArg (eval z) eq
  norm_num [D,eval_mul,eval_sub,eval_pow,eval_ofNat] at ew' eq'
  have hz : a.eval z = 0 := by
    rcases eq' with h|h
    · simpa [h] using ew'
    exact h
  obtain ⟨a',ha'⟩ := dvd_iff_isRoot.mpr (show a.IsRoot z from hz)
  rw [ha'] at hu
  exact ⟨C (4:K)⁻¹*(3*a'^2+u),by linear_combination C (4:K)⁻¹*hu-U*h₄⟩

end J2.Eightfold.Light
