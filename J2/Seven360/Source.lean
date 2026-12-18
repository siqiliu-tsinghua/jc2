module

public import J2.Seven360.Position

/-! # Reduction of three-site rectangular data modulo seventeen -/

@[expose] public section
noncomputable section
namespace J2.Seven360
open Polynomial Poles Residue
open scoped Classical

open Seven348 Seven348.Triple
open Good IsLocalRing

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {P Q R : Plane K} {f M G U B : K[X]} {J r c : K}

structure Source (r J : K) (M G U B : K[X]) (c : K) : Prop where
  count : ({r,1,0} : Finset K).card = 3
  clock : ClockData (Cleared.base r) M G c
  pos : c ≠ 0
  first : U.natDegree ≤ 15
  fifth : B.natDegree ≤ 3
  degree : (GD.twoFactor 2 9 1 (Cleared.base r) M U).natDegree ≤ 9
  localAt : ∀ z ∈ ({r,1,0} : Finset K), ∃ d σ,
    Local (Cleared.base r) M (GD.twoFactor 2 9 1 (Cleared.base r) M U) B J z d σ

theorem source (t : Sites 24 P Q f J {r,1,0} M) (hr : r ≠ 0) (hr' : r ≠ 1)
    (hp : Moment.Box P 8 48) (hq : Moment.Box Q 12 72) :
    ∃ G U B c, Source r J M G U B c := by
  obtain ⟨hc,hs⟩ := base_of hr hr'
  have hm : M.natDegree = 3 := by have := t.width; omega
  obtain ⟨G,hG,he⟩ := t.reduced (by omega)
  obtain ⟨U,hu,hd,hD⟩ := primitive hp t hc he
  obtain ⟨H,c,hn,b⟩ := clock_data (nodes_monic _) t.top
    ((nodes_degree _).trans hc) hm (show G.natDegree = 12 by omega) he
  obtain ⟨Z,g,hz⟩ := t.bounded hp.right hq.right (n := 21) (by omega)
  have cle : Cleared.Clearing P Q Z {r,1,0} 21 := ⟨by omega,hz,g.relation⟩
  obtain ⟨B,hB⟩ := g.dvd t (i := 5) (k := 4) (by decide)
  refine ⟨H,U,B,c,hc,?_,hn,hu,?_,?_,?_⟩
  · rw [← hs]; exact b
  · by_cases hv : B = 0
    · simp [hv]
    have ha := (bounds cle t hp hq).1
    rw [hB,natDegree_mul ((nodes_monic _).pow _).ne_zero hv,natDegree_pow,nodes_degree,hc] at ha
    omega
  · rw [← hs]; exact hd
  intro z hz
  obtain ⟨g,y,w⟩ := window hc hz
  obtain ⟨d,σ,hd,hf,he,hi,h₁,h₅,hv⟩ := (position (by simp) t cle hz w hD hB).read
  rw [← hs]
  exact ⟨d,σ,hd,hf,he,hi,h₁,h₅,g,y,w,hv⟩

structure Datum (T M U B : K[X]) (c : K) : Prop where
  monic : T.Monic
  degree : T.natDegree = 3
  mother : M.Monic
  size : M.natDegree = 3
  apart : M.coeff 2-T.coeff 2 ≠ 0
  points : Three T
  first : U.natDegree ≤ 15
  fifth : B.natDegree ≤ 3
  low : (GD.twoFactor 2 9 1 T M U).natDegree ≤ 9
  nonzero : c ≠ 0 ∨ U ≠ 0 ∨ B ≠ 0
  localAt : ∀ z, T.eval z = 0 → Record T M (GD.twoFactor 2 9 1 T M U) B c z

theorem reduce (h : Sites 24 P Q f J {r,1,0} M) (hr : r ≠ 0) (hr' : r ≠ 1)
    (hp : Moment.Box P 8 48) (hq : Moment.Box Q 12 72) :
    ∃ (A : ValuationSubring K), CharP (ResidueField A) 17 ∧ ∃ T M U B c,
      Datum (K := ResidueField A) T M U B c := by
  obtain ⟨G,U,B,c,t⟩ := source h hr hr' hp hq
  have hf : f = Cleared.base r^7*M := by rw [← (base_of hr hr').2,h.factor]
  let s : Finset K := {r,1,0}
  choose! d σ hσ using t.localAt
  let χ : K → K := fun z => Check.value (σ z) 257
  obtain ⟨A,θ,hA,hn,hm,ht⟩ := Conjugate.place
    (show (s.image χ).card ≤ 3 from Finset.card_image_le.trans t.count.le)
  obtain ⟨S,N,p⟩ := project A t.clock t.pos hf (h.order 0 (by simp)) (h.order 1 (by simp))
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

end J2.Seven360
