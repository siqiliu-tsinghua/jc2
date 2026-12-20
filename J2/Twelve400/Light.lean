module

public import J2.Minors.Bound
public import J2.RatioMoment.Translation

/-! # The first coefficients at each light point have rank at most one -/

@[expose] public section
noncomputable section
namespace J2.Twelve400
open Polynomial Residue

variable {K : Type*} [Field K]
    {P Q H R U V G S T : Plane K} {f g l A B W p q D L F : K[X]}
    {u v z J a b d c : K} {i j k N m n : ℕ}

open Minors Hankel

variable {M : ℕ → K[X]} {d E F : ℕ} {c : ℤ}

theorem before_multiple (h : RatioMoment.Before P Q m N i) (hd : m ≤ j) :
    Value P (y K^j*Q) m N i 0 := by
  obtain ⟨_,B,R,hp,hb,_⟩ := h.base 0
  obtain ⟨V,H,Z,T,hc,he,_⟩ := hp.data
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hd
  have hu : Value P (B*y K^j*Q) m N i 0 :=
    ⟨B,0,⟨hp.monic,bound_zero _ _,V,y K^j*Q,Z,0,hc,he,by ring⟩,hb,by simp [entry]⟩
  exact h.congr hu (by rw [map_mul,hb,pow_add,map_mul,map_pow,border_y])

private theorem coeff_pair (hp : X^i ∣ p) (hq : X^i ∣ q) :
    (p*q).coeff (i+i) = p.coeff i*q.coeff i := by
  obtain ⟨p,rfl⟩ := hp
  obtain ⟨q,rfl⟩ := hq
  have he (a : ℕ) (r : K[X]) : (X^a*r).coeff a = r.eval 0 := by
    simpa only [zero_add,coeff_zero_eq_eval_zero] using coeff_X_pow_mul r a 0
  rw [mul_mul_mul_comm,← pow_add,he,he,he,eval_mul]

theorem rank [CharZero K] [IsAlgClosed K]
    (t : Minors.Table P Q H m N d M) (hm : 0 < m) (hs : Moment.Ratio P Q E F c)
    (hc : c*m ≤ E) (hi : i+i+(2+2*d+1)*E < N)
    (hb : (((2:ℤ)*E+(i+i)-2*F)*m < 2*2*E))
    (h : ∀ j ≤ 2*d, X^i ∣ M j) (hj : j+2 ≤ 2*d) :
    (M j).coeff i*(M (j+2)).coeff i = (M (j+1)).coeff i*(M (j+1)).coeff i := by
  let I (r : Fin 2) := j/2+r.val
  let J (s : Fin 2) := (j-j/2)+s.val
  have he : (block M I J).det.coeff (i+i) = 0 := by
    by_contra hx
    exact hb.not_ge (t.order hm hs hc hi (fun _ => by unfold I;omega)
      (fun _ => by unfold J;omega) hx)
  rw [Matrix.det_fin_two] at he
  change (M (j/2+0+(j-j/2+0))*M (j/2+1+(j-j/2+1)) -
    M (j/2+0+(j-j/2+1))*M (j/2+1+(j-j/2+0))).coeff (i+i) = 0 at he
  rw [show j/2+0+(j-j/2+0) = j by omega,show j/2+1+(j-j/2+1) = j+2 by omega,
    show j/2+0+(j-j/2+1) = j+1 by omega,show j/2+1+(j-j/2+0) = j+1 by omega,
    coeff_sub,coeff_pair (h _ (by omega)) (h _ (by omega)),
    coeff_pair (h _ (by omega)) (h _ (by omega)),sub_eq_zero] at he
  exact he

theorem before_rank [CharZero K] [IsAlgClosed K] (h : RatioMoment.Before P Q m N i)
    (hm : 0 < m) (hd : m ≤ 2*d) (hs : Source P Q E F c)
    (hc : c*m ≤ E) (hi : i+i+(2+2*d+1)*E < N)
    (hb : ((2:ℤ)*E+(i+i)-2*F)*m < 2*2*E) (hj : 0 < j) :
    Value P (y K^j*Q) m N i 0 := by
  have hn : i < N := by omega
  have ho : Moment.Order P Q E F c := by
    obtain ⟨a,ha⟩ := hs
    rw [Moment.Order,ha]
    exact dvd_mul_left _ _
  have hr : Moment.Ratio P Q E F c := by simpa only [pow_one,mul_one] using (ho.power 1).as_ratio
  obtain ⟨_,B,R,hp,hB,_⟩ := h.base 0
  have ht (j : ℕ) : ∃ M, Read P (y K^j*Q) B m N M := by
    obtain ⟨_,D,S,hs,hD,_⟩ := h.base j
    exact ⟨_,(show Read P (y K^j*Q) D m N (slice S (m-1)) from ⟨_,hs,rfl⟩).swap
      (show Read P (y K^0*Q) B m N (slice R (m-1)) from ⟨_,hp,rfl⟩) (hD.trans hB.symm)⟩
  choose M ht using ht
  have hv (k j : ℕ) : Value P (y K^j*Q) m N k ((M j).coeff k) := by
    obtain ⟨S,hS,he⟩ := ht j
    exact ⟨_,_,hS,hB,by rw [← he,slice_coeff]⟩
  have hw (j : ℕ) (_ : j ≤ 2*d) : X^i ∣ M j :=
    X_pow_dvd_iff.mpr fun k hk => (hv k j).unique (h.zero k hk j) (by omega)
  have hm' (n j : ℕ) (he : m ≤ j+n) (hj : 0 < j) : (M j).coeff i = 0 := by
    induction n generalizing j with
    | zero => exact (hv i j).unique (before_multiple h he) hn
    | succ n ih =>
      by_cases hz : m ≤ j
      · exact (hv i j).unique (before_multiple h hz) hn
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      have ha := rank (d := d) (M := M) (fun j _ => ht j) hm hr hc hi hb hw (j := j) (by omega)
      rw [ih (j+2) (by omega) (by omega),mul_zero] at ha
      exact mul_self_eq_zero.mp ha.symm
  exact hm' m j (by omega) hj ▸ hv i j

theorem before_eval (h : RatioMoment.Before P Q m N i)
    (h₀ : Value P Q m N i v) (hz : ∀ j, 0 < j → Value P (y K^j*Q) m N i 0) (G : Plane K) :
    Value P (G*Q) m N i ((border G).eval 0*v) := by
  suffices he : ∀ j : ℕ, Value P (G*(y K^j*Q)) m N i
      ((border G).eval 0*(if j = 0 then v else 0)) by simpa using he 0
  induction G using MvPolynomial.induction_on with
  | C a =>
    intro j
    simp only [border_C,eval_C]
    by_cases hj : j = 0
    · simpa [hj] using h₀.pad a 0
    simpa [hj] using (hz j (by omega)).pad a 0
  | add A B ha hb =>
    intro j
    rw [map_add,eval_add,add_mul,add_mul]
    exact (ha j).add (hb j)
  | mul_X A t ih =>
    intro j
    rcases (show t = 0 ∨ t = 1 by omega) with rfl|rfl
    · change Value P (A*x K*_) _ _ _ (((border (A*x K)).eval 0)*_)
      rw [map_mul,border_x,eval_mul,eval_zero,mul_zero,zero_mul,mul_comm A,mul_assoc]
      simpa using h.positive A (by decide : 0 < 1) j
    change Value P (A*y K*_) _ _ _ (((border (A*y K)).eval 0)*_)
    rw [map_mul,border_y,eval_mul,eval_X,mul_zero,zero_mul,mul_assoc,
      ← mul_assoc (y K),← pow_succ']
    simpa using ih (j+1)

end J2.Twelve400
