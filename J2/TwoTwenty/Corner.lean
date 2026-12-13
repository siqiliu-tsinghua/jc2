module

public import J2.TwoTwenty.System

/-! # The two pure corners and the finite projective equations -/

@[expose] public section
noncomputable section
namespace J2.TwoTwenty
open Polynomial

variable {R : Type*} [CommRing R] {n v : R} {p : Coords R} {k h k' h' : ℕ → R}

theorem System.congr (hs : System n v k h p) (hk : ∀ i < 10, k i = k' i)
    (hh : ∀ i, 23 ≤ i → i < 31 → h i = h' i) :
    System n v k' h' p := by
  refine ⟨by rw [← hk 0 (by decide),hs.unit],hs.square,?_,hs.zero,
    by rw [← hk 1 (by decide),hs.one],?_⟩
  · have ht := hs.fourth
    simp only [fourthForm,squared,entry1,entry2,entry3,entry4,
      hk 1 (by decide),hk 2 (by decide),hk 3 (by decide),hk 4 (by decide)] at ht ⊢
    exact ht
  · intro i hi
    have ht : resonance k h i = resonance k' h' i := by
      unfold resonance
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [hk _ (by omega),hh _ (by omega) (by omega)]
    rw [row,← ht,← hk _ (by omega),← hk _ (by omega),← hk _ (by omega)]
    exact hs.rows i hi

variable {K : Type*} [Field K] [CharZero K] {r s : ℕ} {f g u : Polynomial K} {J : K}

theorem Pure.root (hp : Pure r s f g J) (hk : GD.Jet 1 r 31 f u) :
    GD.Agree 31 (u^s) g := by
  have hg : GD.Jet s r 31 f g :=
    (GD.jet_iff hk.den hk.base (by rw [← coeff_zero_eq_eval_zero,hp.g0])).mpr hp.segment.gap
  have hh : GD.Jet s r 31 f (u^s) := by
    refine ⟨hk.den,hk.base,by rw [eval_pow,hk.value,one_pow],?_⟩
    have he := hk.congr.pow s
    rw [pow_one] at he
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact he
  exact GD.Agree.of_coeff (hh.unique hg)

theorem Pure.fifth (hp : Pure 3 4 f g J) (hk : GD.Jet 1 3 31 f u) :
    GD.Agree 31 (u*f) g ∧ GD.Agree 31 (u^5*f) (g^2) := by
  have hh := hp.root hk
  have hf := hk.congr
  rw [pow_one] at hf
  constructor
  · refine ((GD.Agree.refl u).mul hf.symm).trans ?_
    rw [← pow_succ']
    exact hh
  · refine ((GD.Agree.refl (u^5)).mul hf.symm).trans ?_
    rw [← pow_add,show 5+3 = 4*2 by rfl,pow_mul]
    exact hh.pow 2

theorem finite_system [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 55 r s 45 10 5 1 5 4 9) (hrs : r+s = 7) :
    ∃ (f g u : Polynomial K) (J a c l A w : K), Pure r s f g J ∧ GD.Jet 1 r 31 f u ∧
      System (3/13) (9/2) u.coeff (u^5).coeff (point a c l A w) := by
  obtain ⟨f,g,J,a,c,b,T,hp,hs⟩ := scalar_from_branch h hrs
  have hr : 0 < r := Nat.zero_lt_one.trans h.degrees.one_lt
  obtain ⟨u,hk⟩ := GD.jet_exists (f := f) 1 31 hr (by rw [← coeff_zero_eq_eval_zero,hp.f0])
  obtain ⟨l,A,w,hw⟩ := hs.system hk
  exact ⟨f,g,u,J,a,c,l,A,w,hp,hk,hw⟩

theorem no_resonance [IsAlgClosed K] {P Q H : Plane K} {z : K}
    (h : Branch P Q H z 55 2 5 45 10 5 1 5 4 9) :
    ∃ (f g u : Polynomial K) (J a c l A w : K), Pure 2 5 f g J ∧ GD.Jet 1 2 31 f u ∧
      System (3/13) (9/2) u.coeff (fun _ => 0) (point a c l A w) := by
  obtain ⟨f,g,u,J,a,c,l,A,w,hp,hk,hs⟩ := finite_system h (by decide)
  refine ⟨_,_,_,_,_,_,_,_,_,hp,hk,hs.congr (fun _ _ => rfl) ?_⟩
  intro i hi hi'
  rw [(hp.root hk).coeff hi']
  exact coeff_eq_zero_of_natDegree_lt (by rw [hp.dg]; omega)

end J2.TwoTwenty
