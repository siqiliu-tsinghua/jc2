module

public import J2.ThreeNinetyOne.Eleven.TangentTest

/-! # Recovering first-order observations from the free coordinates -/

@[expose] public section
noncomputable section
namespace J2.ThreeNinetyOne.Eleven
open Polynomial GD Good IsLocalRing

namespace Septic

variable {K : Type*} [Field K] {O : ValuationSubring K}
    {f g h l t r w : K[X]} {a b c d e p q u v z : K} {n i j k m : ℕ}
    {F G H : Polynomial (ResidueField O)} {A B D U V Z : ResidueField O}

open Tangent Check.LinearMod
namespace Image

variable {x : ℕ → ResidueField O} {fr : Frame O p q d n x}
    {r s : ℕ → Tangent.Layer} {l : ℕ}

theorem observe [CharP (ResidueField O) 7] (ha : Tangent.Tracks fr (r i) a) (hc : (r i).checked) :
    Red O (d*a) (action n (matrix r) x i) := by
  obtain ⟨_,y,hy,hr⟩ := ha
  have hn := fr.enough
  have hv := hy.add ((Packs.axis x (by omega : 0 < n)).scale ((r i).c/7))
  have he := hv.read hc.2.2.2.2
  have h₁ := hr.add (fr.tail hc)
  rw [← he] at h₁
  rw [show d*(a-(r i).ref p q)+d*(r i).ref p q = d*a by ring] at h₁
  simpa only [action,matrix,Tangent.Layer.finalRow,Int.cast_natCast] using h₁

/-- The first k rows of r vanish. Its last m rows are a choice of free
coordinates. Rows of s are observations to be read in those coordinates. -/
structure Certificate (k m l : ℕ) (r s : ℕ → Tangent.Layer)
    (a b c : ℕ → ℕ) : Prop where
  valid : ∀ i : Fin k, (r i).checked
  aligned : ∀ i j : Fin (k+m), (matrix r i j-packed b i j) % 7 = 0
  inverse : ∀ i j : Fin (k+m),
    (product (k+m) (packed a) (packed b) i j-identity i j) % 7 = 0
  read : ∀ i : Fin l, (s i).checked
  values : ∀ i : Fin l, ∀ j : Fin m,
    (product (k+m) (matrix s) (packed a) i (k+j.val)-packed c i j) % 7 = 0

variable [CharP (ResidueField O) 7] {a' b' c' : ℕ → ℕ} {t' : ℕ → K}

theorem project {fr : Frame O p q d (k+m) x} (cert : Certificate k m l r s a' b' c')
    (hr : ∀ i < k, Tangent.Tracks fr (r i) 0) (hs : ∀ i < l, Tangent.Tracks fr (s i) (t' i))
    (hn : ∃ i < k+m, x i ≠ 0) :
    ∃ y : ℕ → ResidueField O, (∃ i < m, y i ≠ 0) ∧
      ∀ i < l, Red O (d*t' i) (action m (packed c') y i) := by
  let z := action (k+m) (packed b') x
  have hz (i : ℕ) (hi : i < k) : z i = 0 := by
    change action _ _ x i = 0
    rw [← Check.LinearMod.change (p:=7) cert.aligned (by omega : i < k+m) x]
    exact (observe (hr i hi) (cert.valid ⟨i,hi⟩)).of_eq_zero (mul_zero _)
  have hx (i : ℕ) (hi : i < k+m) : action (k+m) (packed a') z i = x i := by
    unfold z
    rw [action_comp,Check.LinearMod.change (p:=7) cert.inverse hi x]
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
  have he : action (k+m) (matrix s) x i =
      action (k+m) (matrix s) (action (k+m) (packed a') z) i := by
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hx j (Finset.mem_range.mp hj)]
  rw [action_comp] at he
  have ho := observe (hs i hi) (cert.read ⟨i,hi⟩)
  rw [he,action,Finset.sum_range_add,Finset.sum_eq_zero
    (fun j hj => by rw [hz _ (Finset.mem_range.mp hj),mul_zero]),zero_add] at ho
  convert ho using 1
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hv := cert.values ⟨i,hi⟩ ⟨j,Finset.mem_range.mp hj⟩
  have ht : (product (k+m) (matrix s) (packed a') i (k+j):ResidueField O) =
      (packed c' i j:ResidueField O) := by
    rw [← sub_eq_zero,← Int.cast_sub,CharP.intCast_eq_zero_iff _ 7]
    exact Int.dvd_of_emod_eq_zero hv
  rw [ht]

end Image

end Septic

end J2.ThreeNinetyOne.Eleven
