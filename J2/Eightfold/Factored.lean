module

public import J2.Eightfold.Radial
public import J2.Eightfold.Split

/-! # The factorization of the normalized light polynomial in either degree -/

@[expose] public section
noncomputable section
namespace J2.Eightfold.Mother
open Polynomial TwoRoots

variable {K : Type*} [Field K] {M L f S : Polynomial K} {a b c d : K} {k n : ℕ}

/-- In the two-point chart, the difference of the two factors is a monomial
after raising the lower degree to four. -/
def factored (k : ℕ) (L : Polynomial K) (d : K) :=
  L*((1-X)^(4-k)*L+C d*X^2)

theorem shape (dm : L.natDegree = k) (hk : k ≤ 4)
    (he : M = C c*(L*(L+C d*((X-C a)*(X-C b))^2))) (hm : M.eval a ≠ 0) :
    ∃ (T : Polynomial K) (r : K), T.natDegree ≤ k ∧ T.coeff 0 = 1 ∧
      C (M.eval a)⁻¹*binary a b (k+4) M = factored k T r := by
  have hm' : M.eval a = c*(L.eval a)^2 := by rw [he]; simp [sq]
  have hc : c ≠ 0 := by intro h; simp [hm',h] at hm
  have hn : L.eval a ≠ 0 := by intro h; simp [hm',h] at hm
  refine ⟨C (L.eval a)⁻¹*binary a b k L,(L.eval a)⁻¹*d*(a-b)^4,
    (natDegree_C_mul_le ..).trans (binary.degree a b dm.le),?_,?_⟩
  · rw [coeff_C_mul,binary.bottom,inv_mul_cancel₀ hn]
  let H := (X-C a)*(X-C b)
  have dh : H.natDegree ≤ 2 := by unfold H; compute_degree
  have dh' : (H^2).natDegree ≤ 4 := by rw [natDegree_pow]; omega
  have hw : (L+C d*H^2).natDegree ≤ 4 :=
    natDegree_add_le_of_degree_le (dm.le.trans hk) ((natDegree_C_mul_le ..).trans dh')
  have hu := natDegree_mul_le.trans (Nat.add_le_add dm.le hw)
  have ht : binary a b 4 L = (1-X)^(4-k)*binary a b k L := by
    have hi := binary.mul a b (show (1:Polynomial K).natDegree ≤ 4-k by simp) dm.le
    rwa [one_mul,binary.one,Nat.sub_add_cancel hk] at hi
  have hb : binary a b 4 (H^2) = ((C a-C b)^2*X)^2 := by
    rw [sq,binary.mul a b dh dh,show H = _ from rfl,pair_form,← sq]
  have hs : C (M.eval a)⁻¹*C c = (C (L.eval a)⁻¹)^2 := by
    rw [← map_mul,← map_pow,hm',mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc,mul_one,inv_pow]
  rw [show M = _ from he] at hs
  rw [he,binary.scale a b hu,binary.mul a b dm.le hw,binary.add,ht,binary.scale a b dh',hb,
    ← mul_assoc,hs,factored,map_mul,map_mul,map_pow,map_sub]
  ring

variable [CharZero K] [IsAlgClosed K]

theorem from_square (h : Clock 2 3 f S 1) (s : Square f ((X-C a)*(X-C b)) M)
    (hd : M.natDegree = k+4) (hk : k ≤ 4) (hn : k+4+3*n=26)
    (ho : ∀ z : K, f.rootMultiplicity z ≤ 8) :
    ∃ (T G : Polynomial K) (d : K), T.natDegree ≤ k ∧ T.coeff 0 = 1 ∧
      Chart (k+4) n (factored k T d) G := by
  obtain ⟨hm,G,hg⟩ := from_pair h s.light hd hn s.mother ho s.orders
  have dh : ((X-C a)*(X-C b)).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero _) (X_sub_C_ne_zero _),natDegree_X_sub_C,natDegree_X_sub_C]
  obtain ⟨L,c,d,dl,he⟩ := s.split dh hd hk
  obtain ⟨T,r,dt,ht,hf⟩ := shape dl hk he hm
  rw [hf] at hg
  exact ⟨T,G,r,dt,ht,hg⟩

end J2.Eightfold.Mother
