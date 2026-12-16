module

public import J2.SevenEight.Head
public import J2.Good.Polynomial

/-! # A nonzero specialization of the positive layers -/

@[expose] public section
noncomputable section
namespace J2.SevenEight
open Good IsLocalRing MvPolynomial

variable {K : Type*} [Field K] {P Q H U V : Plane K}
    {a t b c z J : K} {e k n m i j : ℕ} {R f : Polynomial K}
    {u v w d r s : K}
    {A : ValuationSubring K} {S T : Plane (ResidueField A)}
    {a' u' v' w' b' c' t' : ResidueField A}

abbrev Index := Fin 6 ⊕ Bool × Fin 8 × Fin 9

def coord (P Q : Plane K) (u v w b c t : K) : Index → K
  | .inl i => ![u,v,w,b,c,t] i
  | .inr (q,i,j) => entry (if q then Q else P) (i.val+1) j.val

def order : Index → ℕ
  | .inl i => ![2,3,4,8,12,13] i
  | .inr (_,i,_) => i.val+1

theorem coord_scale (P Q : Plane K) (u v w b c t r : K) (i : Index) :
    coord (J2.dilate r 1 1 P) (J2.dilate r 1 1 Q)
      (u*r^2) (v*r^3) (w*r^4) (b*r^8) (c*r^12) (t*r^13) i =
      coord P Q u v w b c t i*r^order i := by
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i <;> rfl
  all_goals simp [order,coord,entry_dilate,mul_comm]

structure Reduced (P Q : Plane K) (a u v w b c t : K) : Prop extends
    Frame P Q a u v w b c t where
  corner : entry P 0 2 ≠ 0
  live : ∃ i, coord P Q u v w b c t i ≠ 0

theorem Reduced.change (h : Reduced P Q a u v w b c t) (hs : s ≠ 0) :
    Reduced (J2.dilate 1 s⁻¹ (s^7) P) (J2.dilate 1 s⁻¹ (s^8) Q) (s^11*a)
      (u*s) (v*s) (w*s) (b*s^13) (c*s^14) (t*s^14) := by
  refine ⟨h.toFrame.change hs,by simp [entry_dilate,h.corner,hs],?_⟩
  obtain ⟨i,hi⟩ := h.live
  refine ⟨i,?_⟩
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i <;> simp [coord,hs] at hi ⊢ <;> exact hi
  all_goals simp [coord,entry_dilate,hs] at hi ⊢
  all_goals exact hi

theorem Wing.integral (h : Wing e P) (hh : ∀ j ≤ e, entry P 0 j ∈ A) (he : e ≤ 8)
    (hi : ∀ i : Fin 8, ∀ j : Fin 9, entry P (i.val+1) j.val ∈ A) :
    ∃ S, RedPlane A P S := by
  apply RedPlane.of_entry
  intro i j
  by_cases hn : e < i+j
  · rw [entry_zero h.degree (by omega)]; exact zero_mem _
  cases i with
  | zero => exact hh _ (by omega)
  | succ i => exact hi ⟨i,by omega⟩ ⟨j,by omega⟩

theorem Wing.reduce (h : Wing e P) (hp : RedPlane A P S) : Wing e S :=
  ⟨hp.bound h.degree,(hp.coeff 0 e).eq (Red.one A) h.top,
    fun i j hi => hp.zero_entry (h.low i j hi),hp.zero_entry h.clean⟩

theorem Frame.reduce (h : Frame P Q a u v w b c t) (hp : RedPlane A P S) (hq : RedPlane A Q T)
    (ha : Red A a a') (hu : Red A u u') (hv : Red A v v') (hw : Red A w w')
    (hb : Red A b b') (hc : Red A c c') (ht : Red A t t') :
    Frame S T a' u' v' w' b' c' t' := by
  have hn : Red A (-2) (-2) := by simpa using (Red.nat A 2).neg
  refine ⟨h.left.reduce hp,h.right.reduce hq,hq.zero_entry h.shear,
    (hp.coeff _ _).eq ((hn.mul (hp.coeff _ _)).mul hu) h.mid,
    (hp.coeff _ _).eq ((hp.coeff _ _).mul (hu.pow 2)) h.base,?_⟩
  have hx := RedPlane.first A
  have hz : RedPlane A (moveY (bend u v w)) (moveY (bend u' v' w')) := by
    simp only [moveY,bend,map_add,map_mul,map_pow,along_C,along_X]
    exact (RedPlane.second A).sub ((((RedPlane.constant hu).mul (hx.pow 2)).add
      ((RedPlane.constant hv).mul (hx.pow 3))).add ((RedPlane.constant hw).mul (hx.pow 4)))
  have hj := hp.bracket hq 7 8
  rw [h.eqn] at hj
  exact hj.unique (((((RedPlane.constant ha).mul (hz.pow 3)).add
    ((RedPlane.constant hb).mul ((hx.pow 8).mul hz))).add
    ((RedPlane.constant hc).mul (hx.pow 12))).add ((RedPlane.constant ht).mul (hx.pow 13)))

theorem red_coord (hp : RedPlane A P S) (hq : RedPlane A Q T)
    (hu : Red A u u') (hv : Red A v v') (hw : Red A w w')
    (hb : Red A b b') (hc : Red A c c') (ht : Red A t t') (i : Index) :
    Red A (coord P Q u v w b c t i) (coord S T u' v' w' b' c' t' i) := by
  rcases i with i|⟨(_|_),i,j⟩
  · fin_cases i <;> simp [coord] <;> assumption
  · exact hp.coeff _ _
  exact hq.coeff _ _

theorem Integral.reduce (hi : Integral A P Q a) (h : Frame P Q a u v w b c t)
    (hm : ∀ i, coord P Q u v w b c t i ∈ A) (hl : ∃ i, coord P Q u v w b c t i = 1) :
    ∃ S T : Plane (ResidueField A), ∃ a u v w b c t : ResidueField A,
      Reduced S T a u v w b c t := by
  obtain ⟨a',ha⟩ := Red.exists_of_mem hi.source
  obtain ⟨u',hu⟩ := Red.exists_of_mem (show u ∈ A from hm (.inl 0))
  obtain ⟨v',hv⟩ := Red.exists_of_mem (show v ∈ A from hm (.inl 1))
  obtain ⟨w',hw⟩ := Red.exists_of_mem (show w ∈ A from hm (.inl 2))
  obtain ⟨b',hb⟩ := Red.exists_of_mem (show b ∈ A from hm (.inl 3))
  obtain ⟨c',hc⟩ := Red.exists_of_mem (show c ∈ A from hm (.inl 4))
  obtain ⟨t',ht⟩ := Red.exists_of_mem (show t ∈ A from hm (.inl 5))
  obtain ⟨S,hp⟩ := h.left.integral hi.p (by decide) (fun i j => hm (.inr (false,i,j)))
  obtain ⟨T,hq⟩ := h.right.integral hi.q (by decide) (fun i j => hm (.inr (true,i,j)))
  obtain ⟨_,hy,hne⟩ := hi.live
  obtain ⟨i,he⟩ := hl
  refine ⟨_,_,_,_,_,_,_,_,_,h.reduce hp hq ha hu hv hw hb hc ht,
    ((hp.coeff 0 2).unique hy).trans_ne hne,i,?_⟩
  exact ((red_coord hp hq hu hv hw hb hc ht i).eq (Red.one A) he).trans_ne one_ne_zero

theorem reduce [CharZero K] [IsAlgClosed K] (g : Branch P Q H z 40 7 8 30 10 10 3 10 7 3) :
    ∃ A : ValuationSubring K, CharP (ResidueField A) 47 ∧
      ∃ S T : Plane (ResidueField A), ∃ a u v w b c t : ResidueField A, Reduced S T a u v w b c t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h,ha,ht⟩ := frame g
  obtain ⟨A,hA⟩ := Good.over_prime K (by decide : Nat.Prime 47)
  obtain ⟨U,V,a,u,v,w,b,c,t,hh,hi,hn⟩ := h.over (A := A) ha ht
  obtain ⟨r,_,hm,i,hl⟩ := Good.weighted A (coord U V u v w b c t) order
    (by rintro (j|⟨_,j,_⟩); · fin_cases j <;> decide
        exact Nat.succ_pos _) ⟨.inl 5,hn⟩
  refine ⟨A,hA,Integral.reduce ?_ (hh.weighted r) ?_ ⟨i,(coord_scale ..).trans hl⟩⟩
  · refine ⟨?_,?_,hi.source,?_⟩
    · simpa [entry_dilate] using hi.p
    · simpa [entry_dilate] using hi.q
    simpa [entry_dilate] using hi.live
  intro k
  rw [coord_scale]
  exact hm k

end J2.SevenEight
