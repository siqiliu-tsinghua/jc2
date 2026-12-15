module

public import J2.Dense.Roots
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Separable

/-! # Checking a separating parameter by counting simple roots -/

@[expose] public section
noncomputable section
namespace J2.Dense
open Polynomial

variable {K : Type*} [Field K] [IsAlgClosed K] {A B C M : K[X]}

/-- The number of simple roots of the parameter polynomial is a lower
bound on the size of the product. The degree bound gives the converse.
Consequently the parametrization covers every triple, even if the three
polynomials have not been factored individually. -/
theorem triples {x y z : K} (f g h : K → K) (s : K → K → K → K)
    (hm : M ≠ 0) (ha : A ≠ 0) (hb : B ≠ 0) (hc : C ≠ 0)
    (hd : A.natDegree*(B.natDegree*C.natDegree) ≤ M.natDegree)
    (he : ∀ t, M.eval t = 0 → (derivative M).eval t ≠ 0 ∧
      A.eval (f t) = 0 ∧ B.eval (g t) = 0 ∧ C.eval (h t) = 0 ∧ s (f t) (g t) (h t) = t)
    (hx : A.eval x = 0) (hy : B.eval y = 0) (hz : C.eval z = 0) :
    M.eval (s x y z) = 0 ∧ f (s x y z) = x ∧ g (s x y z) = y ∧ h (s x y z) = z := by
  classical
  have hsep : M.Separable := by
    rw [Separable,isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    intro t
    change M.eval t ≠ 0 ∨ (derivative M).eval t ≠ 0
    exact or_iff_not_imp_left.mpr (fun h => (he t (not_not.mp h)).1)
  let T := A.roots.toFinset ×ˢ (B.roots.toFinset ×ˢ C.roots.toFinset)
  let R := M.roots.toFinset
  let u := fun t => (f t,g t,h t)
  have hu {t} (ht : t ∈ R) : M.eval t = 0 :=
    (mem_roots hm).mp (Multiset.mem_toFinset.mp ht)
  have hh : R.image u ⊆ T := by
    intro a hex
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hex
    obtain ⟨_,h₁,h₂,h₃,_⟩ := he t (hu ht)
    simp only [T,u,Finset.mem_product,Multiset.mem_toFinset,mem_roots ha,mem_roots hb,mem_roots hc]
    exact ⟨h₁,h₂,h₃⟩
  have hi : (R.image u).card = R.card := by
    apply Finset.card_image_iff.mpr
    intro a h₁ b h₂ h₃
    apply_fun (fun t : K × K × K => s t.1 t.2.1 t.2.2) at h₃
    change s (f a) (g a) (h a) = s (f b) (g b) (h b) at h₃
    rwa [(he a (hu h₁)).2.2.2.2,(he b (hu h₂)).2.2.2.2] at h₃
  have ht (p : K[X]) : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (card_roots' p)
  have hall : R.image u = T := by
    apply Finset.eq_of_subset_of_card_le hh
    rw [hi,show R.card = M.natDegree from
      (Multiset.toFinset_card_of_nodup (nodup_roots hsep)).trans
        (IsAlgClosed.splits M).natDegree_eq_card_roots.symm]
    simp only [T,Finset.card_product]
    exact (Nat.mul_le_mul (ht A) (Nat.mul_le_mul (ht B) (ht C))).trans hd
  have ht' : (x,y,z) ∈ R.image u := by
    rw [hall]
    simp only [T,Finset.mem_product,Multiset.mem_toFinset,mem_roots ha,mem_roots hb,mem_roots hc]
    exact ⟨hx,hy,hz⟩
  obtain ⟨t,ht'',hxt⟩ := Finset.mem_image.mp ht'
  simp only [u,Prod.mk.injEq] at hxt
  rw [← hxt.1,← hxt.2.1,← hxt.2.2,(he t (hu ht'')).2.2.2.2]
  exact ⟨hu ht'',rfl,rfl,rfl⟩

end J2.Dense
