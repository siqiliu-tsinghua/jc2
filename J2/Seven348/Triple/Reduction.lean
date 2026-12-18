module

public import J2.Seven348.Triple.Source

/-! # The characteristic-seventeen system of cubics and infinitesimal rows -/

@[expose] public section
noncomputable section
namespace J2.Seven348.Triple
open Polynomial Poles Residue
open scoped Classical

variable {K : Type*} [Field K] {f M G U B T D : K[X]} {J r c : K}

structure Three (T : K[X]) : Prop where
  roots : ∃ p q r, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ T.eval p = 0 ∧ T.eval q = 0 ∧ T.eval r = 0

structure Datum (T M U B : K[X]) (c : K) : Prop where
  monic : T.Monic
  degree : T.natDegree = 3
  mother : M.Monic
  size : M.natDegree = 3
  apart : M.coeff 2-T.coeff 2 ≠ 0
  points : Three T
  first : U.natDegree ≤ 15
  fifth : B.natDegree ≤ 3
  low : (GD.twoFactor 2 9 1 T M U).natDegree ≤ 8
  nonzero : c ≠ 0 ∨ U ≠ 0 ∨ B ≠ 0
  localAt : ∀ z, T.eval z = 0 → Record T M (GD.twoFactor 2 9 1 T M U) B c z

open Good IsLocalRing

theorem base_red {A : ValuationSubring K} {y : ResidueField A} (h : Red A r y) :
    RedPoly A (Cleared.base r) (Cleared.base y) :=
  ((RedPoly.var A).mul ((RedPoly.var A).sub (RedPoly.one A))).mul ((RedPoly.var A).sub h.const)

theorem Projection.base {A : ValuationSubring K} {S N : Polynomial (ResidueField A)}
    (p : Projection A (Cleared.base r) M S N) :
    Three S ∧ ∀ y, S.eval y = 0 → ∃ z ∈ ({r,1,0} : Finset K), Red A z y := by
  have he : (Cleared.base r).eval r = 0 := by simp [Cleared.base]
  obtain ⟨y,hy,_⟩ := p.sites _ he
  have hs := p.first.eq (base_red hy) rfl
  obtain ⟨_,hn,_,_⟩ := p.root he hy
  rw [hs] at hn ⊢
  refine ⟨⟨y,1,0,?_,?_,one_ne_zero,by simp [Cleared.base],by simp [Cleared.base],
    by simp [Cleared.base]⟩,?_⟩
  · intro he; simp [he,Cleared.base,derivative_mul] at hn
  · intro he; simp [he,Cleared.base,derivative_mul] at hn
  intro z hz
  simp only [Cleared.base,eval_mul,eval_sub,eval_X,eval_one,eval_C,mul_eq_zero,sub_eq_zero] at hz
  rcases hz with (rfl|rfl)|rfl
  · exact ⟨0,by simp,Red.zero _⟩
  · exact ⟨1,by simp,Red.one _⟩
  exact ⟨r,by simp,hy⟩

theorem reduce [CharZero K] [IsAlgClosed K] {P Q R : Plane K} (h : Triple P Q R f J r) :
    ∃ (A : ValuationSubring K), CharP (ResidueField A) 17 ∧ ∃ T M U B c,
      Datum (K := ResidueField A) T M U B c := by
  obtain ⟨M,G,U,B,c,hf,t⟩ := source h
  let s : Finset K := {r,1,0}
  choose! d σ hσ using t.localAt
  let χ : K → K := fun z => Check.value (σ z) 257
  obtain ⟨A,θ,hA,hn,hm,ht⟩ := Conjugate.place
    (show (s.image χ).card ≤ 3 from Finset.card_image_le.trans t.count.le)
  obtain ⟨S,N,p⟩ := project A t.clock t.pos hf h.leftRoot h.rightRoot
  have hχ (z : K) (hz : z ∈ s) : θ ≠ Check.value (σ z) 257 :=
    fun he => hn (Finset.mem_image.mpr ⟨z,hz,he.symm⟩)
  have h₀ := hσ 0 (by simp)
  have h₁ := h₀.phase p (Red.zero _) hm ht (hχ _ (by simp [s]))
  obtain ⟨a,e,W,Z,_,ha,hu,hb,hv⟩ :=
    projective_pair A h₀.unit U (C (8*d 0^4)⁻¹*B)
  rw [← mul_assoc,← map_mul] at hb
  have hd := twoFactor_red p.first p.second hu
  rw [GD.twoFactor_scale] at hd
  obtain ⟨hs,hy⟩ := p.base
  refine ⟨A,hA,S,N,W,Z,e,p.monic,p.degree,p.mother,p.size,p.distinct,hs,
    hu.degree ((natDegree_C_mul_le ..).trans t.first),
    hb.degree ((natDegree_C_mul_le ..).trans t.fifth),
    hd.degree ((natDegree_C_mul_le ..).trans t.degree),hv,?_⟩
  intro z hz
  obtain ⟨x,hx,hx'⟩ := hy z hz
  exact (hσ x hx).record p hx' hm ht (hχ x hx) h₀.unit h₁ ha hd hb

end J2.Seven348.Triple
