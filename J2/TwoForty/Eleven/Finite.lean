module

public import Mathlib.Algebra.Field.ZMod
public import J2.TwoForty.Eleven.Unique
public import J2.TwoForty.Eleven.Table
public import J2.TwoForty.Eleven.Maps

/-! # Independence of the two sets of three moment vectors -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.AtEleven

variable {K : Type*} [Field K] {p q r w : Params K} {f g : Seq K}

def Zero (w : Params K) := (∀ i, w.main i = 0) ∧ w.u = 0 ∧ w.v = 0 ∧ w.s = 0

theorem det_zero {A B C : K × K × K} {x y z : K}
    (h : det3 A B C ≠ 0) (he : triple 1 z (triple x y A B) C = (0,0,0)) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  simp only [triple,Prod.mk.injEq,one_mul] at he
  obtain ⟨h₁,h₂,h₃⟩ := he
  refine ⟨?_,?_,?_⟩ <;> apply (mul_eq_zero.mp _).resolve_left h <;> unfold det3
  · linear_combination (B.2.1*C.2.2-B.2.2*C.2.1)*h₁ +
      (B.2.2*C.1-B.1*C.2.2)*h₂+(B.1*C.2.1-B.2.1*C.1)*h₃
  · linear_combination (C.2.1*A.2.2-C.2.2*A.2.1)*h₁ +
      (C.2.2*A.1-C.1*A.2.2)*h₂+(C.1*A.2.1-C.2.1*A.1)*h₃
  · linear_combination (A.2.1*B.2.2-A.2.2*B.2.1)*h₁ +
      (A.2.2*B.1-A.1*B.2.2)*h₂+(A.1*B.2.1-A.2.1*B.1)*h₃

structure Basis (f g : Seq K) (p q r : Params K) : Prop where
  first : Conditions f p
  second : Conditions f q
  third : Conditions f r
  sp : Short p
  sq : Short q
  sr : Short r
  det : det3 (read f g p) (read f g q) (read f g r) ≠ 0
  p₁ : p.main 13 = 1
  p₂ : p.u = 0
  p₃ : p.s = 0
  q₁ : q.main 13 = 0
  q₂ : q.u = 1
  q₃ : q.s = 0
  r₁ : r.main 13 = 0
  r₂ : r.u = 0
  r₃ : r.s = 1

theorem Basis.vanish [CharP K 19] (h : Basis f g p q r)
    (hf : f 0 = 1) (hw : System f g w) (hs : Short w) : Zero w := by
  have he : w = combine 1 w.s (combine (w.main 13) w.u p q) r := by
    apply hw.1.unique ((h.first.combine_ok h.second _ _).combine_ok h.third _ _)
      hs ((h.sp.combine_ok h.sq _ _).combine_ok h.sr _ _) hf
    all_goals simp [combine,h.p₁,h.p₂,h.p₃,h.q₁,h.q₂,h.q₃,h.r₁,h.r₂,h.r₃]
  have hm := hw.2
  rw [he,read_mix,read_mix] at hm
  obtain ⟨ha,hb,hc⟩ := det_zero h.det hm
  rw [ha,hb,hc] at he
  rw [he]
  simp [Zero,combine]

theorem Basis.map {E : Type*} [Field E] (h : Basis f g p q r) (φ : K →+* E) :
    Basis (φ ∘ f) (φ ∘ g) (p.map φ) (q.map φ) (r.map φ) := by
  have hc {t : Params K} (ht : Conditions f t) : Conditions (φ ∘ f) (t.map φ) := by
    refine ⟨fun i hi hl => by rw [high_map,ht.above i hi hl,map_zero],?_,?_⟩
    · rw [two_map,ht.two,map_mul,map_ofNat]; rfl
    · rw [three_map,ht.three,map_mul,map_ofNat]; rfl
  have hl {t : Params K} (ht : Short t) : Short (t.map φ) := by
    intro i hi; simp [Params.map,ht _ hi]
  refine ⟨hc h.first,hc h.second,hc h.third,hl h.sp,hl h.sq,hl h.sr,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hm := φ.injective.ne h.det
    simpa only [read_map,det3,map_add,map_sub,map_mul,map_zero] using hm
  all_goals simp [Params.map,h.p₁,h.p₂,h.p₃,h.q₁,h.q₂,h.q₃,h.r₁,h.r₂,h.r₃]

namespace Table

local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

theorem basis {n m d : ℕ} {e : Bool} (ht : test e n m d = true) :
    Basis (bin n) (bin m) (base e) simple fixed := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,he,h₀⟩ := ht
  refine ⟨valid h₁,valid h₂,valid h₃,?_,by simp [Short,simple],
    by intro i hi; simp [fixed,show i ≠ 0 by omega],he.trans_ne h₀,?_,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro i hi
    cases e <;> simp [base] <;> rw [List.getElem?_eq_none (by simp; omega)] <;> rfl
  cases e <;> decide +kernel

theorem exclude [CharP K 19] {n m d : ℕ} {e : Bool} (ht : test e n m d = true)
    (hw : System (Polynomial.coeff ((1+Polynomial.X)^n)) (Polynomial.coeff ((1+Polynomial.X)^m)) w)
    (hs : Short w) : Zero w := by
  let φ := ZMod.castHom (dvd_refl 19) K
  have hc (i : ℕ) : φ ∘ bin i = Polynomial.coeff ((1+Polynomial.X)^i) := by
    ext j
    simp [bin,Polynomial.coeff_one_add_X_pow]
  have hb := (basis ht).map φ
  rw [hc,hc] at hb
  exact hb.vanish (by simp [Polynomial.coeff_one_add_X_pow]) hw hs

end Table

end J2.TwoForty.AtEleven
