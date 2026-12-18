module

public import J2.Twenty345.Variation.Map
public import J2.Twenty345.Seven.Separate

/-! # Reduction to a quintic and its degree-twelve polynomial part in characteristic seven -/

@[expose] public section
noncomputable section
namespace J2.Twenty345.Variation
open Polynomial GD Residue
open scoped Classical

open TwoFiftyFive.Triple ClockReduction
variable {ι K : Type*} [Field K] {s : Finset ι} {x y : ι → K} {m : ι → ℕ}
    {A B F H L G W : K[X]} {z a b c d : K}

structure State (s : Finset ι) (x : ι → K) (a : K) : Prop where
  size : s.card = 5
  unit : a ≠ 0
  value : ∀ i ∈ s, x i^11*gap s x i = a
  vanish : Quiet s x (X^12) (X^17 /ₘ sites s x)

theorem shifted (h : mute s x m A) (hs : Shape s m 5 0 5 6) (ha : a ≠ 0)
    (hc : ∀ i ∈ fibre s m 3, gap s x i = a)
    (hL : part s x m 1 = (X-C z)^5) (hG : part s x m 0 = (X-C z)^6)
    (hA : A = C b*(X-C z)) (hb : b ≠ 0) :
    State (fibre s m 3) (fun i => x i-z) a := by
  let y i := x i-z
  have hxy (i : ι) (_ : i ∈ s) : x i = z+1*y i := by simp [y]
  have he (k : ℕ) : (part s x m k).comp (C z+C 1*X) = part s y m k := by
    simpa [part] using sites_affine (fibre s m k) x y z 1 (fun i hi => hxy i (mem_fibre.mp hi).1)
  have hl : part s y m 1 = X^5 := by rw [← he,hL];simp
  have hg : part s y m 0 = X^6 := by rw [← he,hG];simp
  have hl' : part s y m 2 = 1 := by rw [part,Finset.card_eq_zero.mp hs.doubles];simp [sites]
  have ht := h.affine hs hxy one_ne_zero (W := X) (c := b⁻¹) (by
    rw [hA,mul_comp,C_comp,← mul_assoc,← map_mul,inv_mul_cancel₀ hb];simp)
  refine ⟨hs.triples,ha,?_,?_⟩
  · intro i hi
    have hu := gap_affine (mem_fibre.mp hi).1 x y z 1 hxy
    rw [one_pow,one_mul] at hu
    rw [← hc i hi,hu,← sites_derivative y (mem_fibre.mp hi).1]
    have hf := (factored y hs.upper).1
    rw [hf,hl,hg,hl',mul_one,derivative_mul,derivative_mul]
    have hz : (part s y m 3).eval (y i) = 0 := sites_eval _ hi
    have hd : (derivative (part s y m 3)).eval (y i) = gap (fibre s m 3) y i :=
      sites_derivative _ hi
    simp only [eval_add,eval_mul,hz,hd,eval_pow,eval_X]
    unfold y
    ring
  · unfold mute at ht
    dsimp only at ht
    rw [hl,hg,show (X:K[X])*X^5*X^6 = X^12 by ring,high,
      show (X:K[X])^5*(X^6)^2 = X^17 by ring] at ht
    exact ht

open Seven IsLocalRing

theorem state [IsAlgClosed K] {S : Finset K} {M : K → ℕ} {f U : K[X]} {u v : K}
    (g : Link f S M u c A U v) (h : mute S id M A)
    (V : ValuationSubring K) [CharP (ResidueField V) 7] :
    ∃ (y : K → ResidueField V) (e : ResidueField V), State (fibre S M 3) y e := by
  obtain ⟨x,w,B,E,hx,l,p,hb,he,a,d,r,hd,hr,hB⟩ := framed g V
  have h₀ := h.affine g.shape (y := V.subtype ∘ x) hr hd hB
  have hv := h₀.reduce V.subtype_injective (residue V)
  obtain ⟨hw,z,hz⟩ := separate hx (cluster g.shape) l hb.le p (he.le.trans g.linearU)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < num S M 3 by rw [g.shape.triples];decide)
  obtain ⟨hi,hm⟩ := mem_fibre.mp hi
  have h₁ := unit_gap hx hw hi hm
  rw [← residue_ne_zero_iff_isUnit,gap_map] at h₁
  obtain ⟨b,hb,hb'⟩ := hz.base
  exact ⟨_,_,shifted hv g.shape h₁ (fun j hj => same_gap hx (mem_fibre.mp hj).1
    (mem_fibre.mp hj).2 hi hm) hz.allL hz.allG hb' hb⟩

end J2.Twenty345.Variation
