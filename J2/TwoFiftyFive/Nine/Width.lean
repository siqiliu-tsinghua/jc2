module

public import J2.TwoFiftyFive.Nine.Numbers
public import J2.TwoFiftyFive.Nine.Signal
public import J2.Transfer.Companion

/-! # Width two at a simple marked root and width one at a double marked root -/

@[expose] public section
noncomputable section
namespace J2.TwoFiftyFive.Nine
open Polynomial Residue Poles

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {P Q R W : Plane K}
    {f g : Polynomial K} {a J z : K} {t : K} {m r : ℕ}

namespace Sheet
variable (h : Sheet P Q R f g a J)
include h

omit [CharZero K] [IsAlgClosed K] in
theorem back : border (invert 1 50 P) = g^10 :=
  (h.hp.bound.border_reindex 1).trans h.faceP

omit [CharZero K] [IsAlgClosed K] in
theorem starts (hz : (border (invert 1 50 P)).rootMultiplicity z = m) :
    Starts (center z (invert 1 50 P)) m := by
  rw [h.back,← h.faceP] at hz
  rw [← hz]
  let v : Arc K := ⟨1,1,1,y K+MvPolynomial.C z,z,by decide,by decide,by decide,
    by simp,by simp [y]⟩
  exact v.starts h.hp

omit [CharZero K] [IsAlgClosed K] in
theorem reverse_source : Source (invert 1 50 P) (invert 1 75 Q) 40 60 (-2) := by
  obtain ⟨_,ht⟩ := table (m := 50) (n := 75) h.table.monic (by decide) (by decide : 0 < 1)
    h.hp.bound h.hq.bound
  exact ht.source h.source (by decide) rfl rfl

theorem deep (hw : WeightedPole (invert 1 50 P) (y K-MvPolynomial.C t) 40 2 z m)
    (hr : r = 1 ∨ r = 2 ∧ z = t) (hm : m ≤ 10+20*r) :
    Bound (inward (3-r) 1) (center z (invert 1 50 P)) (-40) := by
  let U := center z (invert 1 50 P)
  have hs : Starts U m := h.starts hw.order
  have hk := hw.pos
  have hr' : r = 1 ∨ r = 2 := hr.imp_right And.left
  have hz : (faceCol (dir 1 1) 50 P).rootMultiplicity z = m := by
    rw [h.faceP,← h.back,hw.order]
  have hd : 10 ∣ m := by rw [← hz,h.faceP,order_pow h.gm.ne_zero]; exact dvd_mul_right _ _
  obtain ⟨u,v,hu,hv,hle,hb,ht⟩ := slope hs hk (by decide : 0 < 40)
  have hdv : x K^((r-1)*u) ∣ zoom u v (center z (y K-MvPolynomial.C t)) := by
    rcases hr with rfl|⟨rfl,rfl⟩
    · simp
    simp [center,zoom]
  obtain ⟨w,l,hl,_,hw',hi⟩ := hw.descend hu hv hle hb hdv
  have hi' : (v:ℤ)*40-u*m ≤ (v*2-r*(u:ℤ))*l := by
    rw [Nat.cast_sub hle,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ r)] at hi
    push_cast at hi
    convert hi using 1
    ring
  rcases hle.eq_or_lt with heq|hlt
  · have h₀ : 0 ≤ (v:ℤ)*2-r*(u:ℤ) := by
      rw [← Nat.cast_mul,heq,Nat.cast_mul,Nat.cast_ofNat,sub_self] at hi'
      exact nonneg_of_mul_nonneg_left hi' (Int.natCast_pos.mpr hl)
    have h₁ : (u:ℤ) ≤ v*(3-(r:ℤ)) := by rcases hr' with rfl|rfl <;> omega
    intro d hd'
    have hh := hb d hd'
    rw [wt_inward] at hh ⊢
    have heq' : (u:ℤ)*m = v*40 := by exact_mod_cast heq
    apply le_of_mul_le_mul_left _ (Int.natCast_pos.mpr hv)
    linear_combination hh - heq' + (d 1:ℤ)*h₁
  obtain ⟨hc,hwide⟩ := ht hlt
  let V : Arc K := ⟨1,u,v,y K+MvPolynomial.C z,z,by decide,by exact_mod_cast hu,
    by exact_mod_cast hv,by simp,by simp [y]⟩
  let p := col (front U m u v)
  have hV : V.Focus P 10 50 ((v:ℤ)*40-u*m) p := by
    apply Arc.focus (v := V) (E := 10) h.hp (by change 1*10 < (50:ℤ); decide) hk hz hb
    change 0 < (v:ℤ)*40-u*m
    rw [sub_pos]; exact_mod_cast hlt
  have hg : Grid U 0 2 0 := (h.parityP.diagonal h.hp.bound).center z
  have hq := layer_border h.second (pow_ne_zero 3 h.monic.ne_zero) 15
  have ho (x : K) (_ : x ≠ 0) : 10 ∣ p.rootMultiplicity x := by
    have := hV.orders h.tall hq h.jn (by decide) h.equation x
    omega
  have hp : p.natDegree = m := hV.degEq.trans hz
  have ht' : p.rootMultiplicity 0 < m := by
    have hh : Split U U (front U m u v) 1 1 m u v := by
      refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hs.front_height hu v,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    exact lt_of_le_of_ne ((order_le_degree _ _).trans_eq hp)
      (fun h' => hh.nonzero_center hv h' rfl)
  obtain ⟨s,hs',he,ht'',hg'⟩ := hg.tight hu hv (by decide) (by decide : 0 < 10)
    hc rfl hp ht' hlt ho
  have hmass : l = p.rootMultiplicity 0 ∨ p.rootMultiplicity 0+s*l ≤ m := by
    rw [hb.border_reindex] at hw'
    change p.rootMultiplicity w = l at hw'
    by_cases h₀ : w = 0
    · rw [h₀] at hw'; exact Or.inl hw'.symm
    have hn : p ≠ 0 := by rintro he; rw [he,natDegree_zero] at hp; omega
    rw [← hw']
    exact .inr ((hg'.mass hn h₀).trans_eq hp)
  obtain ⟨hm',he',hu'⟩ := actual hv hr' hm hd hs' ht' ht'' hmass he hlt hi'
  have hh : 0 < V.b*(3-r)-V.a := by
    change 0 < (v:ℤ)*(3-r)-u
    rcases hr' with rfl|rfl <;> omega
  have hh' : (v:ℤ)*40-u*m = (V.b*(3-r)-V.a)*p.rootMultiplicity 0 := by
    change _ = ((v:ℤ)*(3-r)-u)*_
    rw [hm',he']
    rcases hr' with rfl|rfl <;> norm_num <;> omega
  exact (Arc.Route.first hV).close (by omega) hh hh' hg (by omega : 0 < r)
    (by rcases hr' with rfl|rfl <;> decide) h.tall hq h.jn (by decide) h.equation (by
      intro i hi hh
      rcases hr' with rfl|rfl <;> omega)

end Sheet

end J2.TwoFiftyFive.Nine
