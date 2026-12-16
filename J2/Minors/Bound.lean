module

public import J2.Minors.Group

/-! # Order of a residue determinant at arbitrary multiplicity -/

@[expose] public section
noncomputable section
namespace J2.Minors
open Polynomial Matrix Residue Hankel Moment

variable {K : Type*} [Field K] {P Q B D : Plane K}
  {h i j m N d k l E F a b n : ℕ} {c : ℤ} {z : K}
  {I J U V : Fin h → ℕ} {M L : ℕ → K[X]}

theorem transfer {s : ℕ} (hm : 0 < m) (hb : 0 < b) (hl : a*m ≤ b*E)
    (hh : ¬ Order m E F h i) (hj : b*i+h*(a*(m-1)) = j+a*s)
    (hg : h*h ≤ h+s) : ¬ Order m (b*E-a*m) (b*F) h j := by
  have hj' : (b:ℤ)*i+h*(a*(m-1:ℤ)) = j+a*s := by
    have he : (b:ℤ)*i+h*(a*↑(m-1:ℕ)) = j+a*s := by exact_mod_cast hj
    simpa only [Nat.cast_sub hm,Nat.cast_one] using he
  have hg' : (h:ℤ)*h ≤ h+s := by exact_mod_cast hg
  simp only [Order,not_le] at hh ⊢
  rw [Nat.cast_sub hl,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul]
  linear_combination (b:ℤ)*hh - (m:ℤ)*hj' + (m:ℤ)*a*hg'

theorem budget (hm : 0 < m) (hb : 0 < b) (hl : a*m ≤ b*E)
    (hi : i+(h+2*d+1)*E < N) :
    a*m+(2*d*a+(b*N-a*m-2*d*a)) ≤ b*N ∧
    ∀ j ≤ b*i+h*(a*(m-1)), j+(h+2*d+1)*(b*E-a*m) < b*N-a*m-2*d*a := by
  have ht := Nat.mul_lt_mul_of_pos_left hi hb
  rw [mul_add,mul_left_comm b (h+2*d+1)] at ht
  have h₁ := Nat.mul_le_mul_left (2*d) (Nat.le_mul_of_pos_right a hm)
  have h₂ := Nat.mul_le_mul_left (h+2*d+1) hl
  rw [add_mul,add_mul,one_mul] at h₂
  have h₃ := Nat.mul_le_mul_left h (Nat.mul_le_mul_left a (Nat.sub_le m 1))
  refine ⟨by omega,?_⟩
  intro j hj
  rw [Nat.mul_sub,add_mul (h+2*d) 1 (a*m),add_mul h (2*d) (a*m),one_mul]
  omega

variable [CharZero K] [IsAlgClosed K]

private theorem valid (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] (d m : ℕ) :
    Valid K d m := by
  induction m using Nat.strong_induction_on with
  | h m im =>
    intro P Q B M E F N h i I J c t hm hs hc hi hI hJ ha
    by_contra hn
    induction E using Nat.strong_induction_on generalizing P Q B M F N i I J c with
    | h E ie =>
      have hE : 0 < E := by
        by_contra! he
        obtain rfl : E = 0 := by omega
        exact hn (t.endpoint hm hs (by simpa using hc) (by omega) hI hJ ha)
      obtain ⟨z,e⟩ := t.pure im hm hs hc hi hI hJ ha hn
      obtain ⟨R,S,hr,hj,ha'⟩ := translate hI hJ ha z
      have ht := t.centered hm z
      have he : border (center z B) = X^m := by
        rw [border_center,e,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right]
      obtain ⟨_,tr,_⟩ := ht 0 (by omega)
      have hp := tr.starts hm he (by omega)
      obtain ⟨a,b,hpa,hpb,hle,hw,hu⟩ := Residue.slope hp hm hE
      obtain ⟨hl,hprec⟩ := budget hm hpb hle hi
      obtain ⟨L,t',hzoom⟩ := ht.zoom hm he hpa hpb hw hl
      obtain ⟨j,hij,haj⟩ := moved hzoom hr hj hpb ha'
      have hi' := hprec j (by omega)
      have hn' := transfer hm hpb hle hn hij (by rw [← add_assoc]; exact gaps ha')
      have hs' := (hs.centered z).change hp hm hc hle hw
      have hc' := shift_excess hc hle
      have hlt : b*E-a*m < E := by
        rcases hle.eq_or_lt with h|h
        · omega
        obtain ⟨w,ew⟩ := t'.pure im hm hs' hc' hi' hr hj haj hn'
        obtain ⟨_,tw,_⟩ := t' 0 (by omega)
        obtain ⟨hcop,hwide⟩ := hu h
        have hb := integer_of_full hp hm hpa hpb hcop hwide hw (tw.order hm ew (by omega))
        rw [hb,one_mul]
        have := Nat.mul_pos hpa hm
        omega
      exact ie _ hlt t' hs' hc' hi' hr hj haj hn'

/-- Every nonzero coefficient of an h-row residue minor has index at least
h(F-E) + h² E/m. This includes nonconsecutive row and column selections. -/
theorem Table.order (t : Table P Q B m N d M) (hm : 0 < m)
    (hs : Ratio P Q E F c) (hc : c*m ≤ E) (hi : i+(h+2*d+1)*E < N)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d) (ha : (block M I J).det.coeff i ≠ 0) :
    Order m E F h i :=
  valid K d m t hm hs hc hi hI hJ ha

theorem bound (t : ∀ j ≤ 2*d, Poly P (y K^j*Q) m (M j))
    (hm : 0 < m) (hs : Ratio P Q E F c) (hc : c*m ≤ E)
    (hI : ∀ r, I r ≤ d) (hJ : ∀ s, J s ≤ d)
    (hh : ((h:ℤ)*E+i-h*F)*m < (h:ℤ)*h*E) : (block M I J).det.coeff i = 0 := by
  let N := i+(h+2*d+1)*E+1
  have hi : i+(h+2*d+1)*E < N := Nat.lt_succ_self _
  have hn : 0 < N := by omega
  obtain ⟨B,f,hf,hb,_⟩ := read_jet (t 0 (by omega)) hm hn
  have h' (j) (hj : j ≤ 2*d) :
      ∃ g, Read P (y K^j*Q) B m N g ∧ X^N ∣ M j-g := by
    obtain ⟨_,g,hg,hb',hd⟩ := read_jet (t j hj) hm hn
    exact ⟨g,hg.swap hf (hb'.trans hb.symm),hd⟩
  choose! L hL using h'
  have ht : Table P Q B m N d L := fun j hj => (hL j hj).1
  have he (r s) : X^N ∣ block M I J r s-block L I J r s :=
    (hL (I r+J s) (by specialize hI r; specialize hJ s; omega)).2
  rw [coeff_congr he (by omega : i < N)]
  by_contra ha
  exact hh.not_ge (ht.order hm hs hc hi hI hJ ha)

end J2.Minors
