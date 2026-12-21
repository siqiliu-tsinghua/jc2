module

public import J2.ThreeNinetyOne.Eleven.ThirteenWeighted

/-! # Comparing the true root with the checked reference rows -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Jet

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

variable {fr : Frame γ O ξ d 47 x}

theorem Tracks.replace {fr : Frame γ O ξ d n x} {r : Wide.Layer layout} (ha : Tracks fr r a)
    (hab : Red O (b-a) 0) (hsc : Red O (d*(b-a)) 0) : Tracks fr r b := by
  obtain ⟨ha',t,ht,hc,y,hp,hy⟩ := ha
  refine ⟨by simpa only [sub_add_cancel,zero_add] using hab.add ha',t,ht,hc,y,hp,?_⟩
  rw [show b-t = b-a+(a-t) by ring,mul_add]
  simpa only [zero_add] using hsc.add hy

theorem seeds (fr : Frame γ O ξ d 47 x)
    (hh : Match (Red O) 55 h.coeff (shape (ResidueField O))) (ha : Anchored h ξ)
    (h6 : Red O (d*gap h ξ 6) (x 5))
    (he : ∀ j, 8 ≤ j → j < 49 → Red O (d*gap h ξ j) (x (j-2))) :
    Match (Tracks fr) 49 (seed reference) h.coeff := by
  intro i hi
  have hc : Red O (h.coeff i) (head (reference i)) := by
    rw [show head (reference i) = entry i from heads ⟨i,hi⟩]
    exact hh i (by omega)
  rw [seed]
  split
  · subst i
    exact track fr hc (Packs.axis x (by decide)) h6
  split
  · exact track fr hc (Packs.axis x (by omega)) (he i (by omega) hi)
  exact fixed fr (ha i (by omega))

variable [CharP (ResidueField O) 7]

theorem tracked_pair
    (hi : i < 10)
    (hr : ∀ j < 10, Red O (high2 h.coeff j) 0)
    (hv : ∀ j < 10, Red O (d*high2 h.coeff j) (A*reading U V D Z j))
    (h₃ : x 3 = A*reading U V D Z 0) (h₄ : x 4 = A*reading U V D Z 1) :
    Tracks fr (pair i) (high2 h.coeff i) := by
  have ht : Tracks fr (input [] (Tangent.axis 3)) (high2 h.coeff 0) := by
    apply track fr _ (Packs.axis x (by decide))
    · simpa only [coeffs,sub_zero,h₃] using hv 0 (by decide)
    simpa [head] using hr 0 (by decide)
  have hu : Tracks fr (input [] (Tangent.axis 4)) (high2 h.coeff 1) := by
    apply track fr _ (Packs.axis x (by decide))
    · simpa only [coeffs,sub_zero,h₄] using hv 1 (by decide)
    simpa [head] using hr 1 (by decide)
  apply (((num fr (firstWeight i)).mul ht).add ((num fr (nextWeight i)).mul hu)).replace
  · simpa only [mul_zero,add_zero,sub_zero] using (hr _ hi).sub
      (((Red.nat O (firstWeight i)).mul (hr 0 (by decide))).add
        ((Red.nat O (nextWeight i)).mul (hr 1 (by decide))))
  have he := (hv _ hi).sub (((Red.nat O (firstWeight i)).mul (hv 0 (by decide))).add
    ((Red.nat O (nextWeight i)).mul (hv 1 (by decide))))
  rw [reading_eq _ _ _ _ hi] at he
  convert he using 1 <;> ring

omit [CharP (ResidueField O) 7] in
theorem tracked_zero (fr : Frame γ O ξ d 47 x) (ha : Red O a 0)
    (he : Red O (d*a) 0) : Tracks fr ((0:ℕ):Wide.Layer layout) a := by
  apply (num fr 0).replace
  · simpa only [Nat.cast_zero,sub_zero] using ha
  simpa only [Nat.cast_zero,sub_zero] using he

end Jet

end Thirteen

end J2.ThreeNinetyOne.Eleven
