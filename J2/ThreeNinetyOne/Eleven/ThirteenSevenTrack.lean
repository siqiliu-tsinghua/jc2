module

public import J2.ThreeNinetyOne.Eleven.ThirteenSevenWeighted

/-! # Reading the corrected high columns at weight twenty-one -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Thirteen

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Single Tangent Check.Packed
namespace Seven

variable {δ : K} {ξ : Point K} {η : Point (ResidueField O)}
    {γ : Mode} {x : ℕ → ResidueField O}

variable {fr : Frame γ O ξ d 46 x}

theorem Tracks.replace {fr : Frame γ O ξ d n x} {r : Narrow.Layer layout} (ha : Tracks fr r a)
    (hab : Red O (b-a) 0) (hsc : Red O (d*(b-a)) 0) : Tracks fr r b := by
  obtain ⟨ha',t,ht,hc,y,hp,hy⟩ := ha
  refine ⟨by simpa only [sub_add_cancel,zero_add] using hab.add ha',t,ht,hc,y,hp,?_⟩
  rw [show b-t = b-a+(a-t) by ring,mul_add]
  simpa only [zero_add] using hsc.add hy

theorem seeds (fr : Frame γ O ξ d 46 x)
    (hh : Match (Red O) 55 h.coeff (shape (ResidueField O))) (ha : Anchored h ξ)
    (h6 : Red O (d*gap h ξ 6) (x 4))
    (he : ∀ j, 8 ≤ j → j < 49 → Red O (d*gap h ξ j) (x (j-3))) :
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

theorem Control.homogeneous (y : Control O ξ δ η) (r : Terms)
    (ht : ∀ m ∈ r, weight m.1 = γ) :
    Red O (δ^γ*coeffs ξ r) (coeffs η r) := by
  induction r with
  | nil => rw [coeffs,coeffs,mul_zero]; exact Red.zero _
  | cons m l ih =>
    obtain ⟨m,i⟩ := m
    have he := y.monomial m
    rw [show weight m = γ from ht (m,i) (by simp)] at he
    rw [coeffs,coeffs,mul_add,mul_left_comm]
    exact ((Red.nat O i).mul he).add (ih (fun j hj => ht j (List.mem_cons_of_mem _ hj)))

theorem tracked_rise [CharP (ResidueField O) 7] {fr : Frame 21 O ξ (δ^21) 46 x} (y : Control O ξ δ η)
    (h₁ : x 1 = coeffs η rise) : Tracks fr (input rise (scaleWord (-1) (Tangent.axis 1))) 0 := by
  refine track fr ?_ ((Packs.axis x (by decide : 1 < 46)).scale (-1)) ?_
  · simpa [head,rise,index] using Red.zero O
  simpa only [h₁,zero_sub,Int.cast_neg,Int.cast_one,neg_one_mul,mul_neg] using
    (y.homogeneous (γ:=21) rise (by decide)).neg

variable [CharP (ResidueField O) 7]

theorem tracked_pair {fr : Frame 21 O ξ (δ^21) 46 x} (y : Control O ξ δ η)
    (hi : i < 10)
    (hr : ∀ j < 10, Red O (high2 h.coeff j) 0)
    (hv : ∀ j < 10, Red O (δ^21*high2 h.coeff j) (A*Jet.reading U V D Z j))
    (h₃ : x 2 = A*Jet.reading U V D Z 0 - coeffs η (drift 4))
    (h₄ : x 3 = A*Jet.reading U V D Z 1 - coeffs η (drift 3)) :
    Tracks fr (pair i) (high2 h.coeff i) := by
  have ht : Tracks fr (input (drift 4) (Tangent.axis 2)) (high2 h.coeff 0) := by
    refine track fr ?_ (Packs.axis x (by decide)) ?_
    · simpa [head,drift,index] using hr 0 (by decide)
    rw [mul_sub,h₃]
    exact (hv 0 (by decide)).sub (y.homogeneous (drift 4) (by decide))
  have hu : Tracks fr (input (drift 3) (Tangent.axis 3)) (high2 h.coeff 1) := by
    refine track fr ?_ (Packs.axis x (by decide)) ?_
    · simpa [head,drift,index] using hr 1 (by decide)
    rw [mul_sub,h₄]
    exact (hv 1 (by decide)).sub (y.homogeneous (drift 3) (by decide))
  apply (((num fr (Jet.firstWeight i)).mul ht).add ((num fr (Jet.nextWeight i)).mul hu)).replace
  · simpa only [mul_zero,add_zero,sub_zero] using (hr _ hi).sub
      (((Red.nat O (Jet.firstWeight i)).mul (hr 0 (by decide))).add
        ((Red.nat O (Jet.nextWeight i)).mul (hr 1 (by decide))))
  have he := (hv _ hi).sub (((Red.nat O (Jet.firstWeight i)).mul (hv 0 (by decide))).add
    ((Red.nat O (Jet.nextWeight i)).mul (hv 1 (by decide))))
  rw [Jet.reading_eq _ _ _ _ hi] at he
  convert he using 1 <;> ring

theorem tracked_third {fr : Frame 21 O (point h) (δ^21) 46 x}
    (y : Window O h p q d z a b A B D Z) (h₇ : Red O (δ^21*7) 0) (hi : i < 3) :
    Tracks fr (input (third i) (lit 0)) (high3 h.coeff i) := by
  interval_cases i
  · apply fixed
    simp [coeffs,point,Point.value,third]
  · refine track fr ?_ (Packs.zero _ _) ?_
    · simpa [head,third] using y.high3_zero (by decide : 1 < 15)
    rw [show third 1 = [] from rfl,coeffs,sub_zero,third_eq,← mul_assoc]
    simpa only [zero_mul] using h₇.mul y.unit3
  apply fixed
  simp [coeffs,point,Point.value,third]

end Seven

end Thirteen

end J2.ThreeNinetyOne.Eleven
