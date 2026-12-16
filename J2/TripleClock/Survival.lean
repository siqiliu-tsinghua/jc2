module

public import J2.TripleClock.Reduce
public import J2.Good.Orders
public import J2.GD.Orders

/-! # Root orders retained by the auxiliary identity in characteristic sixty-one -/

@[expose] public section
noncomputable section
namespace J2.TripleClock
open Polynomial Eightfold Eightfold.Mother

variable {K : Type*} [Field K] {F L R V H S T : K[X]} {a b c d e z w u k l j : K}
    {i n m : ℕ}
variable [CharP K 61]

theorem zero_orders (hf : F.Monic) (df : F.natDegree = 3)
    (hl : L.Monic) (dl : L.natDegree = 3) (hr : R.Monic) (dr : R.natDegree = 12)
    (he : clockOp F L R = 0) (x : K) :
    L.rootMultiplicity x = F.rootMultiplicity x ∧ R.rootMultiplicity x = 4*F.rootMultiplicity x := by
  have hn := (hl.mul (hr.pow 3)).ne_zero
  have hh : (↑(13:ℕ):K[X])*derivative F*(L*R^3) = (↑(1:ℕ):K[X])*F*derivative (L*R^3) := by
    rw [derivative_mul,derivative_pow]
    norm_num [map_ofNat]
    unfold clockOp at he
    linear_combination R^2*he
  have ho := Good.orders 61 13 1 hf.ne_zero hn hh x
  rw [rootMultiplicity_mul hn,order_pow hr.ne_zero] at ho
  have h₁ := (order_le_degree F x).trans_eq df
  have h₂ := (order_le_degree L x).trans_eq dl
  have h₃ := (order_le_degree R x).trans_eq dr
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at ho
  interval_cases F.rootMultiplicity x <;> omega

theorem extra (hf : F.Monic) (df : F.natDegree = 3) (hv : V.Monic)
    (he : aux F V = 17*F^8) (x : K) (hh : 0 < F.rootMultiplicity x) :
    7*F.rootMultiplicity x < V.rootMultiplicity x := by
  by_contra! hl
  obtain ⟨p,hp,hp'⟩ := order_factor hf.ne_zero x
  obtain ⟨q,hq,hq'⟩ := order_factor hv.ne_zero x
  let m := F.rootMultiplicity x
  let n := V.rootMultiplicity x
  let T := X-C x
  let U := (m:K[X])*p+T*derivative p
  let W := (n:K[X])*q+T*derivative q
  have hu : T*derivative F = T^m*U := at_order_derivative hp
  have hw : T*derivative V = T^n*W := at_order_derivative hq
  change F = T^m*p at hp
  change V = T^n*q at hq
  have ht : T^(m+n)*(13*U*q-p*W) = T^(m*8+1)*(17*p^8) := by
    calc
      _ = T*aux F V := by
        rw [pow_add]
        unfold aux
        linear_combination -13*V*hu - T^m*U*13*hq + F*hw + T^n*W*hp
      _ = _ := by rw [he,hp,mul_pow,pow_succ T (m*8),pow_mul]; ring
  have hx := eval_eq_zero_of_order_lt (z := x) ht (by dsimp [m,n]; omega)
  simp only [U,W,T,eval_sub,eval_mul,eval_ofNat,eval_add,eval_natCast,eval_X,eval_C,
    sub_self,zero_mul,add_zero] at hx
  have hn : (↑(13*m:ℕ):K) = n := by
    apply mul_right_cancel₀ (mul_ne_zero hp' hq')
    push_cast
    linear_combination hx
  have hd := (CharP.natCast_eq_natCast K 61).mp hn
  have := (order_le_degree F x).trans_eq df
  unfold Nat.ModEq n m at hd
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at hd
  omega

variable [IsAlgClosed K]

theorem collapsed (hf : F.Monic) (df : F.natDegree = 3) (hv : V.Monic)
    (dv : V.natDegree = 22) (he : aux F V = 17*F^8) (hz : F.IsRoot 0) :
    (∀ x, F.IsRoot x → x = 0) ∧ V = F^7*X := by
  have ho (x : K) (hx : F.IsRoot x) :=
    extra hf df hv he x ((rootMultiplicity_pos hf.ne_zero).mpr hx)
  have hd : F^7 ∣ V := by
    apply GD.dvd_of_orders (hf.pow 7).ne_zero
    intro x
    rw [order_pow hf.ne_zero]
    by_cases hx : F.IsRoot x
    · exact (ho x hx).le
    rw [rootMultiplicity_eq_zero hx,mul_zero]
    exact Nat.zero_le _
  obtain ⟨W,hW⟩ := hd
  have hw := hv
  rw [hW] at hw dv
  have hm := (hf.pow 7).of_mul_monic_left hw
  rw [(hf.pow 7).natDegree_mul hm,natDegree_pow,df] at dv
  have hr (x : K) (hx : F.IsRoot x) : W.IsRoot x := by
    have h := ho x hx
    rw [hW,rootMultiplicity_mul hw.ne_zero,order_pow hf.ne_zero] at h
    exact (rootMultiplicity_pos hm.ne_zero).mp (by omega)
  have h₀ : X ∣ W := by simpa using dvd_iff_isRoot.mpr (hr 0 hz)
  have h₁ := eq_of_monic_of_dvd_of_natDegree_le monic_X hm h₀ (by rw [natDegree_X]; omega)
  rw [h₁] at hr hW
  exact ⟨fun x hx => by simpa [IsRoot] using hr x hx,hW⟩

theorem Model.survives (h : Model z w k l L R V) (hn : NontrivialModel z w L R V) :
    ∃ a : K, a ≠ 0 ∧ clockOp (cubic z w) L R = C a := by
  obtain ⟨a,ha⟩ := h.clock
  refine ⟨a,?_,ha⟩
  rintro rfl
  rw [map_zero] at ha
  have hm := cubic_monic z w
  have hd := cubic_degree z w
  have ho := zero_orders hm hd h.lm h.ld h.rm h.rd ha
  have hl : L = cubic z w := by
    symm
    apply eq_of_monic_of_dvd_of_natDegree_le h.lm hm _ (by rw [hd,h.ld])
    exact GD.dvd_of_orders h.lm.ne_zero (fun x => (ho x).1.le)
  have hr : R = cubic z w^4 := by
    symm
    apply eq_of_monic_of_dvd_of_natDegree_le h.rm (hm.pow 4) _ (by rw [natDegree_pow,hd,h.rd])
    exact GD.dvd_of_orders h.rm.ne_zero (fun x => by rw [order_pow hm.ne_zero,(ho x).2])
  have he := h.equation
  rw [hr,← pow_mul] at he
  obtain ⟨hz,hv⟩ := collapsed hm hd h.vm h.vd he (by simp [IsRoot,cubic])
  have hz' := hz z (by simp [IsRoot,cubic])
  have hw' := hz w (by simp [IsRoot,cubic])
  apply hn hz' hw'
  · rw [hl,hz',hw']; simp [cubic]; ring
  · rw [hr,hz',hw']; simp [cubic]; ring
  rw [hv,hz',hw']; simp [cubic]; ring

end J2.TripleClock
