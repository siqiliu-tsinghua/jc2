module

public import J2.Eightfold.First

/-! # A first derivative read from the first tangent of the local angle -/

@[expose] public section
noncomputable section
namespace J2.Eightfold
open Polynomial Residue Poles

variable {K : Type*} [Field K] {P Q U : Plane K} {j k : ℕ} {a b c d v J L z : K} {H G : K[X]}

theorem zoom_first (P : Plane K) :
    coeffX (zoom 1 3 P) 1 = C ((border P).coeff 1)*X := by
  ext j
  rw [coeffX_coeff,coeff_C_mul,coeff_X]
  rcases lt_trichotomy j 1 with hj|rfl|hj
  · have h : j = 0 := by omega
    subst j
    rw [entry_zoom_zero P (by decide) (by decide)]
    simp
  · rw [show 1 = 3*0+1*1 by decide,entry_zoom _ (by decide),border_coeff]
    simp [entry]
  rw [ite_eq_right hj.ne,mul_zero,← slice_coeff,slice_zoom]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

theorem one_comp (H : K[X]) (z : K) :
    (H.comp (X+C z)).coeff 1 = (derivative H).eval z := by
  have he := congrArg (eval (0:K)) (derivative_comp H (X+C z))
  rw [← coeff_zero_eq_eval_zero,coeff_derivative] at he
  simpa [eval_comp] using he

theorem angle_read (h : AtIndex P (U*(y K^j*Q)) 16 2 1 v)
    (hd : (border P).natDegree = 16)
    (hp : coeffX P 1 = C a*(2*X^2*derivative (border P)-2*X*border P))
    (hq : coeffX Q 1 = C a*(2*X^2*derivative (border Q)-3*X*border Q)+C b*border P)
    (hu : border U = C c) (hu' : coeffX U 1 = C d*X) :
    Octuple.Trace (border P) (border Q) (d-(2*(j:K)+5)*a*c) (j+1) v := by
  have hy : coeffX (y K^j) 1 = 0 := by
    ext i
    rw [coeffX_coeff,← slice_coeff,← vertical_X,← map_pow,slice_vertical,coeff_C,coeff_zero]
    simp
  have hpp : coeffX P 1 = C (2*a)*(X*GD.radial (border P)-X*border P) := by
    rw [hp,map_mul,map_ofNat,GD.radial];ring
  have hqq : coeffX (U*(y K^j*Q)) 1 =
      C (2*a)*(X*GD.radial (border (U*(y K^j*Q)))+X*border (U*(y K^j*Q)))+
        (C (d-(2*(j:K)+5)*a*c)*(X^(j+1)*border Q)+border P*(C c*X^j*C b)) := by
    rw [coeffX_first_mul,coeffX_first_mul,map_mul,map_mul,map_pow,border_y,
      hq,hu,hu',hy,GD.radial,map_mul (border (K:=K)),map_mul (border (K:=K)),
      map_pow (border (K:=K)),border_y,hu,derivative_C_mul,derivative_mul]
    simp only [map_sub,map_add,map_mul,map_ofNat,map_natCast]
    cases j with
    | zero => norm_num;ring
    | succ i =>
      rw [derivative_X_pow,Nat.succ_sub_one]
      push_cast
      simp only [pow_succ,map_add,map_one,map_natCast]
      ring
  obtain ⟨R,hR,he,hdiv⟩ := h.read_tangent (n:=14) (by decide) hd hpp hqq
  rw [add_sub_right_comm] at hdiv
  exact ⟨R,hR,he,(dvd_add_left (dvd_mul_right _ _)).mp hdiv⟩

theorem local_read [CharZero K]
    (t : Tie (center z P) (center z Q) 2 3 8 1 3)
    (hf : border P = ((X-C z)^8*H)^2)
    (hj : localJac 6 9 (center z P) (center z Q) = MvPolynomial.C J*x K^13)
    (h : EndForm 2 3 8 3 (initialCol (center z P) 1 3 16) (initialCol (center z Q) 1 3 24)
      (H.eval z) L) (hn : L ≠ 0) (hu : H.eval z ≠ 0)
    (hv : Value (center z P) (center z (vertical ((X-C z)^j*G)*Q)) 16 30 k v)
    (he : 3*k = 10+j) (hl : j ≤ 8) :
    ∃ a : K, 15*a*H.eval z = (derivative H).eval z ∧
      Octuple.Trace (initialCol (center z P) 1 3 16) (initialCol (center z Q) 1 3 24)
        ((derivative G).eval z-(2*(j:K)+5)*a*G.eval z) (j+1) v := by
  have hc : border (center z P) = X^16 * (H.comp (X+C z))^2 := by
    rw [border_center,hf,pow_comp,mul_comp,pow_comp,sub_comp,X_comp,C_comp,add_sub_cancel_right,
      mul_pow,← pow_mul]
  have h₀ : (H.comp (X+C z)).eval 0 = H.eval z := by
    rw [eval_comp,eval_add,eval_X,eval_C,zero_add]
  rw [← h₀] at hu h
  obtain ⟨a,b,ha,hp,hq⟩ := param hc t hj h hn hu
  rw [h₀,← coeff_zero_eq_eval_zero (p:=derivative _),coeff_derivative] at ha
  norm_num [one_comp] at ha
  have hz : zoom 1 3 (center z Q) = x K^24*Cluster.focus 1 3 24 (center z Q) := by
    have ht := t.second
    rw [← Nat.cast_mul] at ht
    exact zoom_eq ht
  let D := center z (vertical G)
  have hw : zoom 1 3 (center z (vertical ((X-C z)^j*G)*Q)) =
      x K^(24+j)*(zoom 1 3 D*(y K^j*Cluster.focus 1 3 24 (center z Q))) := by
    rw [map_mul (vertical (K:=K)),map_pow,map_sub,vertical_X,vertical_C,mul_assoc,
      map_mul (center z),map_pow,
      show center z (y K-MvPolynomial.C z) = y K by
        rw [center,map_sub,subst_y,subst_C,add_sub_cancel_right],
      map_mul (center z),map_mul,map_pow,map_mul,hz,
      show zoom 1 3 (y K) = x K*y K by rw [zoom,subst_y,pow_one],mul_pow,pow_add]
    unfold D
    ring
  have hs := hv.zoom_to (by decide) (by decide : 0 < 1) (by decide : 0 < 3)
    t.first hw (j:=1) (M:=2) (by omega) (by omega)
  refine ⟨a,ha,angle_read hs h.da hp hq ?_ ?_⟩
  · rw [zoom_border (by decide : 0 < 1) (by decide : 0 < 3)]
    simp [D,border_center,eval_comp]
  rw [zoom_first,show border D = G.comp (X+C z) by rw [show D = _ from rfl,border_center,border_vertical],
    one_comp]

theorem trace_cross {A B : K[X]} (h : Octuple.Trace A B c j v)
    (g : Octuple.Trace A B d j z) (ha : A.natDegree = 16) :
    d*v = c*z := by
  obtain ⟨R,hR,hr,hr'⟩ := h
  obtain ⟨S,hS,hs,hs'⟩ := g
  have he : C d*R-C c*S = 0 := by
    refine eq_zero_of_dvd_of_natDegree_lt (show A ∣ C d*R-C c*S from ?_) ?_
    · rw [show C d*R-C c*S =
          C c*(C d*(X^j*B)-S)-C d*(C c*(X^j*B)-R) by ring]
      exact dvd_sub (dvd_mul_of_dvd_right hs' _) (dvd_mul_of_dvd_right hr' _)
    rw [ha]
    apply lt_of_le_of_lt (show _ ≤ 15 from ?_) (by decide : 15 < 16)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_sub,coeff_C_mul,coeff_C_mul,(degree_lt_iff_coeff_zero _ 16).mp hR i (by omega),
      (degree_lt_iff_coeff_zero _ 16).mp hS i (by omega)]
    ring
  have hc := congrArg (fun T : K[X] => T.coeff 15) he
  have h₀ : A.coeff 16 ≠ 0 := by
    rw [← ha,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < A.natDegree by omega))
  apply mul_right_cancel₀ h₀
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,hr,hs,coeff_zero] at hc
  linear_combination hc

end J2.Eightfold
