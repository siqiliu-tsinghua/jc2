module

public import J2.ThreeNinetyOne.Eleven.SingleBundle

/-! # Projection of scaled coefficients from several reference tables -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

namespace Cut
open Tangent Single Single.Wide Check.Packed Check.LinearMod

variable {x : ℕ → ResidueField O} {r s : ℕ → ℕ} {l' : ℕ}

def Aligned (n : ℕ) (w : Word) (b : ℕ) : Prop :=
  w.2 < base ∧ ∀ j : Fin n, ((Tangent.digit w j : ℤ)-↑(b / 16^j.val % 16)) % 7 = 0

instance (n : ℕ) (w : Word) (b : ℕ) : Decidable (Aligned n w b) := by
  unfold Aligned
  infer_instance

variable [CharP (ResidueField O) 7]

theorem read {w : Word} (hc : Aligned n w (r i))
    (hu : Packs n x w A) : action n (packed r) x i = A := by
  rw [← hu.read hc.1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h₁ : (Tangent.digit w j : ResidueField O) = (packed r i j:ResidueField O) := by
    rw [← Int.cast_natCast,← sub_eq_zero,← Int.cast_sub,CharP.intCast_eq_zero_iff _ 7]
    exact Int.dvd_of_emod_eq_zero (hc.2 ⟨j,Finset.mem_range.mp hj⟩)
  rw [h₁]

variable {σ : ℕ → K} {gs : List (ℕ × ℕ)} {L : Layout}
    {fr : Scale O σ d n x gs} {l₀ : List ℕ} {layer : Wide.Layer L}

def Valid (n : ℕ) (gs : List (ℕ × ℕ)) (l₀ : List ℕ) (layer : Wide.Layer L) (b : ℕ) : Prop :=
  layer.checked gs l₀ ∧ Aligned n ((layer.unpack l₀).finalRow gs) b

instance (n : ℕ) (gs : List (ℕ × ℕ)) (l₀ : List ℕ) (layer : Wide.Layer L) (b : ℕ) :
    Decidable (Valid n gs l₀ layer b) := by
  unfold Valid
  infer_instance

theorem assess (h : Wide.Tracks fr layer a)
    (hw : Wide.Window O σ d L l₀) (he : Valid n gs l₀ layer (r i)) :
    Red O (d*a) (action n (packed r) x i) := by
  have hc := he.1
  obtain ⟨_,b,ha,_,y,hy,hr⟩ := h
  have hd := ha.select hw hc.1 hc.2.1
  have hg : readTerms gs (layer.unpack l₀).ref =
      some ((readTerms gs (layer.unpack l₀).ref).getD (lit 0)) := by
    have hv := hc.2.2.1
    cases ht : readTerms gs (layer.unpack l₀).ref <;> simp [ht] at hv ⊢
  obtain ⟨_,hb,ht⟩ := fr.terms hg
  have hv := hy.add hb
  rw [read he.2 hv]
  convert (hr.add ht).add hd using 1
  · simp only [Wide.Layer.unpack]
    ring
  rw [add_zero]

/-- The first k rows of b vanish. The remaining m coordinates are free.
Matrix a is a left inverse and c gives all l' observations in those coordinates. -/
theorem coordinates [CharP K 7] {x : ℕ → K} {a b c : ℕ → ℕ}
    (hinv : ∀ i j : Fin (k+m),
      (product (k+m) (packed a) (packed b) i j-identity i j) % 7 = 0)
    (hvals : ∀ i : Fin l', ∀ j : Fin m,
      (product (k+m) (packed s) (packed a) i (k+j.val)-packed c i j) % 7 = 0)
    (hr : ∀ i < k, action (k+m) (packed b) x i = 0)
    (hn : ∃ i < k+m, x i ≠ 0) :
    ∃ y : ℕ → K, (∃ i < m, y i ≠ 0) ∧
      ∀ i < l', action (k+m) (packed s) x i = action m (packed c) y i := by
  let z := action (k+m) (packed b) x
  have hz (i : ℕ) (hi : i < k) : z i = 0 := by
    change action _ _ x i = 0
    exact hr i hi
  have hx (i : ℕ) (hi : i < k+m) : action (k+m) (packed a) z i = x i := by
    unfold z
    rw [action_comp,Check.LinearMod.change (p:=7) hinv hi x]
    simp [action,identity,hi]
  refine ⟨fun j => z (k+j),?_,?_⟩
  · by_contra! h
    obtain ⟨i,hi,hi'⟩ := hn
    apply hi'
    rw [← hx i hi]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have := Finset.mem_range.mp hj
    by_cases hk : j < k
    · rw [hz _ hk,mul_zero]
    have he := h (j-k) (by omega)
    rw [Nat.add_sub_cancel' (by omega)] at he
    rw [he,mul_zero]
  intro i hi
  have he : action (k+m) (packed s) x i =
      action (k+m) (packed s) (action (k+m) (packed a) z) i := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hx j (Finset.mem_range.mp hj)]
  rw [action_comp] at he
  rw [he,action,Finset.sum_range_add,Finset.sum_eq_zero
    (fun j hj => by rw [hz _ (Finset.mem_range.mp hj),mul_zero]),zero_add]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hv := hvals ⟨i,hi⟩ ⟨j,Finset.mem_range.mp hj⟩
  have ht : (product (k+m) (packed s) (packed a) i (k+j):K) =
      (packed c i j:K) := by
    rw [← sub_eq_zero,← Int.cast_sub,CharP.intCast_eq_zero_iff _ 7]
    exact Int.dvd_of_emod_eq_zero hv
  rw [ht]

theorem project {x : ℕ → ResidueField O} {t' : ℕ → K} {a b c : ℕ → ℕ}
    (hinv : ∀ i j : Fin (k+m),
      (product (k+m) (packed a) (packed b) i j-identity i j) % 7 = 0)
    (hvals : ∀ i : Fin l', ∀ j : Fin m,
      (product (k+m) (packed s) (packed a) i (k+j.val)-packed c i j) % 7 = 0)
    (hr : ∀ i < k, action (k+m) (packed b) x i = 0)
    (hs : ∀ i < l', Red O (d*t' i) (action (k+m) (packed s) x i))
    (hn : ∃ i < k+m, x i ≠ 0) :
    ∃ y : ℕ → ResidueField O, (∃ i < m, y i ≠ 0) ∧
      ∀ i < l', Red O (d*t' i) (action m (packed c) y i) := by
  obtain ⟨y,hy,hx⟩ := coordinates hinv hvals hr hn
  refine ⟨y,hy,fun i hi => ?_⟩
  rw [← hx i hi]
  exact hs i hi

end Cut

end Septic

end J2.ThreeNinetyOne.Eleven
