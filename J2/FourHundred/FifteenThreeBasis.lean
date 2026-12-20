module

public import J2.FourHundred.FifteenThreeMoments
public import J2.Minors.Diagonal
public import J2.Minors.Leading

/-! # A moving basis with one exceptional vector -/

@[expose] public section
noncomputable section
namespace J2.FourHundred.FifteenThree
open Polynomial Residue Hankel Minors
open scoped Classical

variable {K : Type*} [Field K]
  {P Q U V H G R S T B : Plane K} {f g L : K[X]} {a b z J v w u κ t : K}
  {i j l k m n p q d N : ℕ} {α β : K[X]} {D : Plane K}
  {M : ℕ → K[X]} {c : ℕ → ℕ → ℕ → K}

def extra (j : Fin (d+1)) : ℕ := if j = Fin.last d then 0 else 1

theorem powers_free (α : K[X]) (d : ℕ) :
    FreeBorder (fun j : Fin (d+1) => moveY α^j.val) := by
  intro v hv i
  have e := congrArg (fun g : K[X] => (g.comp (X+C (α.eval 0))).coeff i.val) hv
  simp only [sum_comp,mul_comp,C_comp,map_pow,moveY,map_sub,border_y,border_along,
    pow_comp,sub_comp,X_comp,add_sub_cancel_right,zero_comp,coeff_zero] at e
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at e
  · simpa using e
  intro j _ hj
  simp [coeff_X_pow,show i.val ≠ j.val from fun h => hj (Fin.ext h.symm)]

theorem extra_free (ha : α.eval 0 ≠ 0) (hb : β.eval 0 = 0) (d : ℕ) :
    FreeBorder (fun j : Fin (d+1) => moveY α^j.val*moveY β^extra j) := by
  intro v hv
  have he := congrArg (eval 0) hv
  rw [eval_finsetSum,Finset.sum_eq_single_of_mem (Fin.last d) (Finset.mem_univ _)] at he
  · have hz : v (Fin.last d) = 0 := by
      simp [extra,moveY,border_along,ha] at he
      exact he
    apply powers_free α d v
    apply (mul_eq_zero.mp (show (∑ i, C (v i)*border (moveY α^i.val))*X = 0 by
      rw [Finset.sum_mul,← hv]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j = Fin.last d
      · simp [hj,hz]
      simp [extra,hj,moveY,border_along,hb,mul_assoc])).resolve_right X_ne_zero
  intro j _ hj
  simp [extra,hj,moveY,border_along,hb]

theorem bounded (α β : K[X]) (h : p+q ≤ d) :
    Low (moveY α^p*moveY β^q) (d+1) := by
  apply (((bound_moveY α).pow p).mul ((bound_moveY β).pow q)).mono
  simp
  omega

structure Test (α β : K[X]) (c : ℕ → ℕ → ℕ → K) : Prop where
  left : α.eval 0 ≠ 0
  right : β.eval 0 = 0
  table : ∃ P Q B M, Moments P Q (moveY α) (moveY β) c ∧
    Minors.Table Q (P^2) B 100 512 5 M ∧ RationalMinors.Cap 100 300 4 20 512 5 M

def leading (c : ℕ → ℕ → ℕ → K) (q r t' : Fin (d+1) → ℕ) :
    Matrix (Fin (d+1)) (Fin (d+1)) K :=
  Matrix.of fun i j => c (i.val+j.val) (q i+q j) (r i+t' j)

theorem Test.singular (s : Test α β c) (hd : d ≤ 5)
    (q r t' : Fin (d+1) → ℕ) (hdeg : ∀ j, j.val+q j ≤ d)
    (hf : FreeBorder (fun j => moveY α^j.val*moveY β^q j))
    (hi : (∑ i, r i)+(∑ j, t' j) = n) (hn : n < 512)
    (hcap : (d+1)*20+(d+1)*(d+1) < n)
    (hlo : ∀ i j k, k < r i+t' j → c (i.val+j.val) (q i+q j) k = 0) :
    (leading c q r t').det = 0 := by
  obtain ⟨P,Q,B,M,t,h,hc⟩ := s.table
  have h' : Minors.Table Q (P^2) B 100 512 d M := fun j hj => h j (by omega)
  obtain ⟨A,ha,u,hu,he⟩ := h'.moving (Equiv.refl _)
    (fun j => moveY α^j.val*moveY β^q j) (fun j => bounded α β (hdeg j)) hf
  have hh (i j : Fin (d+1)) (k : ℕ) (hk : k < 512) :
      (A i j).coeff k = c (i.val+j.val) (q i+q j) k := by
    apply t.same hk
    obtain ⟨R,hr,er⟩ := ha i j
    rw [pow_add,pow_add,mul_mul_mul_comm (moveY α^i.val)]
    exact ⟨B,R,hr,by rw [← er,slice_coeff]⟩
  have hh' : At n A.det (leading c q r t').det := by
    rw [← hi]
    apply At.det
    intro i j
    have hk : r i+t' j < 512 := by
      rw [← hi] at hn
      exact lt_of_le_of_lt (Nat.add_le_add
        (Finset.single_le_sum (f:=r) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        (Finset.single_le_sum (f:=t') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))) hn
    change At _ _ (c _ _ _)
    rw [← hh i j _ hk]
    have hdiv : X^(r i+t' j) ∣ A i j := X_pow_dvd_iff.mpr fun k he =>
      (hh i j _ (he.trans hk)).trans (hlo i j k he)
    obtain ⟨W,e⟩ := hdiv
    exact ⟨_,e,by rw [e]; simpa using ((coeff_X_pow_mul W (r i+t' j) 0).trans
      (coeff_zero_eq_eval_zero W)).symm⟩
  by_contra hne
  have sharp : Sharp A.det n :=
    ⟨by obtain ⟨_,hw,_⟩ := hh'; exact ⟨_,hw⟩,hh'.coeff.trans_ne hne⟩
  rw [he] at sharp
  have hsharp := Sharp.of_mul hu sharp
  apply hsharp.2
  apply hc (n:=(d+1)*20+(d+1)*(d+1)*4-n) (by omega) (by omega) hn (by omega) _ hsharp.1
  have : 0 < (d+1)*(d+1) := Nat.mul_pos (by omega) (by omega)
  omega

end J2.FourHundred.FifteenThree
