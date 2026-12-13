module

public import J2.TwoTen.Ten.Affine

/-! # Reduction of the two rectangular coefficient tables -/

@[expose] public section
noncomputable section
namespace J2.TwoTen.Ten
open Good IsLocalRing

variable {K : Type*} [Field K] {A : ValuationSubring K} {P Q : Plane K} {s i j : ℕ}
  {e δ c a m J : K} {U V : Plane (ResidueField A)} {e' δ' c' a' m' J' : ResidueField A}

theorem Rect.off (h : Rect s P) (hi : s < i ∨ 2*s < j) : entry P i j = 0 := by
  by_contra hn
  have hm : idx i j ∈ P.support := MvPolynomial.mem_support_iff.mpr hn
  have h₁ := h.width _ hm
  have h₂ := h.height _ hm
  rw [wt_axis,idx_left] at h₁
  rw [wt_axis,idx_right] at h₂
  omega

theorem Rect.integral (h : Rect s P) (hh : IntegralHead A P s) (hs : s ≤ 5)
    (hi : ∀ i : Fin 5, ∀ j : Fin 11, entry P (i.val+1) j.val ∈ A) :
    ∃ U, RedPlane A P U := by
  apply RedPlane.of_entry
  intro i j
  by_cases hn : s < i ∨ 2*s < j
  · rw [h.off hn]; exact zero_mem _
  cases i with
  | zero => exact hh _ (by omega)
  | succ i => exact hi ⟨i,by omega⟩ ⟨j,by omega⟩

theorem Rect.turn_red (h : Rect s P) (hp : RedPlane A P U) :
    RedPlane A (turnW s P) (turnW s U) := by
  have hr : Rect s U := ⟨hp.bound h.width,hp.bound h.height⟩
  have he (i j : ℕ) : Red A (entry (turnW s P) i j) (entry (turnW s U) i j) := by
    rw [h.entry_turn,hr.entry_turn]
    split
    · exact hp.coeff _ _
    exact Red.zero A
  obtain ⟨W,hW⟩ := RedPlane.of_entry (fun i j => (he i j).mem)
  have hh : W = turnW s U := by
    apply MvPolynomial.ext
    intro d
    rw [← idx_eta d]
    exact (hW.coeff _ _).unique (he _ _)
  rwa [hh] at hW

theorem Form.reduce (h : Form s e δ a m P) (hp : RedPlane A P U)
    (he : Red A e e') (hd : Red A δ δ') (ha : Red A a a') (hm : Red A m m') :
    Form s e' δ' a' m' U := by
  have hx := RedPlane.first A
  have hy := RedPlane.second A
  refine ⟨hp.bound h.width,hp.bound h.height,?_,?_⟩
  · exact (hp.substitute hx ((hy.sub ((RedPlane.constant hm).mul hx)).sub
      ((RedPlane.constant ha).mul (hx.pow 2)))).bound h.low
  exact ((h.rect.turn_red hp).substitute hx ((hy.sub (RedPlane.constant he)).sub
    ((RedPlane.constant hd).mul hx))).bound h.high

theorem Monic.reduce (h : Monic P Q J e δ c a m) (hp : RedPlane A P U) (hq : RedPlane A Q V)
    (hj : Red A J J') (he : Red A e e') (hd : Red A δ δ') (hc : Red A c c') (ha : Red A a a')
    (hm : Red A m m') : Monic U V J' e' δ' c' a' m' := by
  refine ⟨⟨h.left.reduce hp he hd ha hm,h.right.reduce hq he hd ha hm,?_⟩,?_,?_⟩
  · have hb := hp.bracket hq 3 5
    rw [h.eqn] at hb
    have hx := RedPlane.first A
    have ht : RedPlane A (path c a m) (path c' a' m') :=
      ((((RedPlane.second A).add ((RedPlane.constant hm).mul hx)).add
        ((RedPlane.constant ha).mul (hx.pow 2))).add ((RedPlane.constant hc).mul (hx.pow 3)))
    exact hb.unique (((RedPlane.constant hj).mul ht).mul
      ((((RedPlane.one A).add ((RedPlane.constant he).mul hx)).mul ht).add
        (((RedPlane.constant hd).mul ((RedPlane.constant he).pow 2)).mul (hx.pow 3))))
  · exact (hp.coeff _ _).unique (by rw [h.p]; exact Red.one A)
  · exact (hq.coeff _ _).unique (by rw [h.q]; exact Red.one A)

abbrev Index := Fin 5 ⊕ (Bool × Fin 5 × Fin 11)

def coord (P Q : Plane K) (e δ c a m : K) : Index → K
  | .inl i => match i.val with
    | 0 => e
    | 1 => δ
    | 2 => c
    | 3 => a
    | _ => m
  | .inr (j,i,k) => entry (if j then Q else P) (i.val+1) k.val

def order : Index → ℕ
  | .inl i => match i.val with
    | 2 => 3
    | 3 => 2
    | _ => 1
  | .inr (_,i,_) => i.val+1

theorem coord_scale (P Q : Plane K) (e δ c a m t : K) (i : Index) :
    coord (J2.dilate t 1 1 P) (J2.dilate t 1 1 Q) (e*t) (δ*t) (c*t^3) (a*t^2) (m*t) i =
      coord P Q e δ c a m i * t^order i := by
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i <;> simp [order,coord]
  all_goals simp [coord,order,entry_dilate,mul_comm]

theorem red_coord (hp : RedPlane A P U) (hq : RedPlane A Q V)
    (he : Red A e e') (hd : Red A δ δ') (hc : Red A c c') (ha : Red A a a')
    (hm : Red A m m') (i : Index) :
    Red A (coord P Q e δ c a m i) (coord U V e' δ' c' a' m' i) := by
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i
    · exact he
    · exact hd
    · exact hc
    · exact ha
    · exact hm
  · exact hp.coeff _ _
  · exact hq.coeff _ _

structure Reduced (P Q : Plane K) (J e δ c a m : K) : Prop extends
    Monic P Q J e δ c a m, Fixed P Q where
  jn : J ≠ 0
  live : ∃ i, coord P Q e δ c a m i ≠ 0

theorem Integral.reduce (hi : Integral A P Q J) (h : Monic P Q J e δ c a m) (hf : Fixed P Q)
    (hu : ∀ i, coord P Q e δ c a m i ∈ A) (hl : ∃ i, coord P Q e δ c a m i = 1) :
    ∃ (U V : Plane (ResidueField A)) (J e δ c a m : ResidueField A), Reduced U V J e δ c a m := by
  obtain ⟨J',hj,hj'⟩ := hi.j
  obtain ⟨e',he⟩ := Red.exists_of_mem (show e ∈ A from hu (.inl 0))
  obtain ⟨δ',hd⟩ := Red.exists_of_mem (show δ ∈ A from hu (.inl 1))
  obtain ⟨c',hc⟩ := Red.exists_of_mem (show c ∈ A from hu (.inl 2))
  obtain ⟨a',ha⟩ := Red.exists_of_mem (show a ∈ A from hu (.inl 3))
  obtain ⟨m',hm⟩ := Red.exists_of_mem (show m ∈ A from hu (.inl 4))
  obtain ⟨U,hp⟩ := h.left.rect.integral hi.p (by decide) (fun i j => hu (.inr (false,i,j)))
  obtain ⟨V,hq⟩ := h.right.rect.integral hi.q (by decide) (fun i j => hu (.inr (true,i,j)))
  refine ⟨_,_,_,_,_,_,_,_,h.reduce hp hq hj he hd hc ha hm,
    ⟨hp.zero_entry hf.first,hq.zero_entry hf.second,hq.zero_entry hf.elim⟩,hj',?_⟩
  obtain ⟨i,hv⟩ := hl
  have hr := red_coord hp hq he hd hc ha hm i
  rw [hv] at hr
  exact ⟨i,(hr.unique (Red.one _)).trans_ne one_ne_zero⟩

theorem Integral.normalize [IsAlgClosed K] (hi : Integral A P Q J) (h : Monic P Q J 1 δ c a m) :
    ∃ (U V : Plane (ResidueField A)) (J e δ c a m : ResidueField A), Reduced U V J e δ c a m := by
  obtain ⟨U,V,hh,hf,hp,hq⟩ := h.fix
  obtain ⟨t,ht,hu,i,hl⟩ := Good.weighted A (coord U V 1 δ c a m) order
    (by rintro (j|⟨_,j,_⟩); · fin_cases j <;> decide
        exact Nat.succ_pos _) ⟨.inl 0,one_ne_zero⟩
  apply Integral.reduce _ (hh.weighted ht)
  · constructor <;> simp [entry_dilate,hf.first,hf.second,hf.elim]
  · intro k; rw [coord_scale]; exact hu k
  · exact ⟨i,(coord_scale ..).trans hl⟩
  refine ⟨?_,?_,hi.j⟩
  · intro j hj
    simpa only [entry_dilate,hp,pow_zero,one_pow,mul_one,one_mul] using hi.p j hj
  intro j hj
  simpa only [entry_dilate,hq,pow_zero,one_pow,mul_one,one_mul] using hi.q j hj

theorem reduce [CharZero K] [IsAlgClosed K] {R : Plane K} {z : K}
    (g : Input P Q R z J) (hz : z ≠ 0) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 37 ∧
      ∃ (U V : Plane (ResidueField A)) (J e δ c a m : ResidueField A), Reduced U V J e δ c a m := by
  obtain ⟨U,V,κ,d,b,v,t,h,hκ⟩ := monic g hz
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 37)
  obtain ⟨U,V,κ,d,b,v,t,hm,hi⟩ := h.over (A := A) hκ
  exact ⟨A,hA,hi.normalize hm⟩

end J2.TwoTen.Ten
