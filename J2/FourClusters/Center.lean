module

public import J2.FourClusters.View

/-! # Fixing the two translations at terminal orders one and five -/

@[expose] public section
noncomputable section
namespace J2.FourClusters
open Polynomial Residue Poles Cluster CommonRow

variable {K : Type*} [Field K]
    {P Q H R U V T W G A B D E : Plane K} {J u v w p q z a b l c : K}
    {f g L M : K[X]} {m n i j k N : ℕ}


theorem taylor (P H : Plane K) :
    ∃ R, subst (x K) (y K+H) P = P+H*MvPolynomial.pderiv 1 P+H^2*R := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0,by simp⟩
  | add p q ih jh =>
    obtain ⟨R,hr⟩ := ih
    obtain ⟨T,ht⟩ := jh
    exact ⟨R+T,by rw [map_add,hr,ht,map_add]; ring⟩
  | mul_X p i ih =>
    obtain ⟨R,hr⟩ := ih
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · change ∃ _, subst _ _ (p*x K) = _
      refine ⟨R*x K,?_⟩
      rw [map_mul,hr,subst_x,show MvPolynomial.X (0:Fin 2) = x K from rfl]
      simp [x]
      ring
    change ∃ _, subst _ _ (p*y K) = _
    refine ⟨R*(y K+H)+MvPolynomial.pderiv 1 p,?_⟩
    rw [map_mul,hr,subst_y,show MvPolynomial.X (1:Fin 2) = y K from rfl]
    simp [y]
    ring

theorem shear_jet (P : Plane K) (c : K) (hi : 0 < i) :
    x K^(i+1) ∣ subst (x K) (shiftY i c) P -
      (P+x K^i*(MvPolynomial.C c*MvPolynomial.pderiv 1 P)) := by
  obtain ⟨R,he⟩ := taylor P (MvPolynomial.C c*x K^i)
  have hh : x K^(i+1) ∣ (MvPolynomial.C c*x K^i)^2*R := by
    rw [mul_pow,← pow_mul]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  rw [shiftY,he,show x K^i*(MvPolynomial.C c*MvPolynomial.pderiv 1 P) =
    MvPolynomial.C c*x K^i*MvPolynomial.pderiv 1 P by ring,add_sub_cancel_left]
  exact hh

theorem adjust (P : Plane K) (c : K) (hi : 0 < i) :
    entry (subst (x K) (shiftY i c) P) i 8 =
      entry P i 8+c*((border P).coeff 9*9) := by
  have hh := entry_pad (MvPolynomial.C c*MvPolynomial.pderiv 1 P) 0 8 i
  rw [zero_add] at hh
  rw [← coeffX_coeff,coeffX_eq (shear_jet P c hi) (by omega : i < i+1),coeffX_coeff,entry_add,
    hh,entry_scale,entry_dy,border_coeff]
  norm_num [entry]

theorem preserve (P : Plane K) (c : K) (hi : i < j) :
    entry (subst (x K) (shiftY j c) P) i k = entry P i k := by
  rw [← coeffX_coeff,coeffX_eq (shear_jet P c (by omega : 0 < j)) (by omega : i < j+1),
    coeffX_add,coeffX_vanish (dvd_mul_right _ _) hi,add_zero,coeffX_coeff]

variable [CharZero K]

theorem center_one (h : EndForm 3 4 3 4 (border A) (border B) u J)
    (hi : 0 < i) :
    ∃ c : K, entry (subst (x K) (shiftY i c) A) i 8 = 0 ∧
      EndForm 3 4 3 4 (border (subst (x K) (shiftY i c) A))
        (border (subst (x K) (shiftY i c) B)) u J := by
  have hn : (border A).coeff 9 ≠ 0 := by
    have hd : (border A).natDegree = 9 := h.da
    rw [← hd,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (fun e => by rw [e,natDegree_zero] at hd; omega)
  refine ⟨-entry A i 8/((border A).coeff 9*9),?_,?_⟩
  · rw [adjust A _ hi,div_mul_cancel₀ _ (mul_ne_zero hn (by norm_num)),add_neg_cancel]
  rwa [border_shear _ hi,border_shear _ hi]

theorem Site.centered (s : Site P Q a b l J) :
    ∃ f A B, View P Q b f A B ∧
      EndForm 3 4 3 4 (border A) (border B) (a*(b-l)) (4*(J/3)) ∧
      entry A 1 8 = 0 ∧ entry A 5 8 = 0 := by
  obtain ⟨f,A,B,h,e⟩ := s.view
  obtain ⟨p,hp,h₁⟩ := center_one e (by decide : 0 < 1)
  obtain ⟨q,hq,h₂⟩ := center_one h₁ (by decide : 0 < 5)
  exact ⟨_,_,_,(h.move p (i := 4) (j := 1) rfl).move q (i := 5) (j := 5) rfl,h₂,
    (preserve _ q (by decide : 1 < 5)).trans hp,hq⟩

end J2.FourClusters
