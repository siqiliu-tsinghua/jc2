module

public import J2.Eleven.Terminal
public import J2.Poles.Translate
public import J2.Poles.Descent
public import J2.OneFifty.Terminal
public import J2.Local.Right
public import J2.Double.Focus

/-! # The 33/12 column with eleven coincident branches -/

@[expose] public section
noncomputable section
open Polynomial
namespace J2.Eleven
open Good

variable {K : Type*} [Field K] {f g l : Polynomial K} {P Q R H : Plane K} {J z : K} {γ : ℕ}
open Residue

structure Data (γ : ℕ) (P Q R : Plane K) (f : Polynomial K) (J : K) : Prop
    extends Poles.Data 3 4 3 2 12 γ P Q R f J where
  root : f.rootMultiplicity 0 = 11

theorem input [CharZero K] (h : Branch P Q H z 45 3 4 33 12 3 1 3 2 11) :
    ∃ U V R : Plane K, ∃ F : Polynomial K, ∃ j : K, Data 4 U V R F j := by
  obtain ⟨U,V,R,F,j,hd,hk,_⟩ := Poles.input h (γ := 4) rfl rfl
  refine ⟨_,_,_,_,_,hd.translate (z^3),?_⟩
  rw [order_comp hd.monic.ne_zero (by rw [map_add,derivative_C]; simp),
    eval_add,eval_X,eval_C,zero_add,hk]

/-- The common elevenfold data, including columns with a nonconstant top row. -/
structure Column (P Q : Plane K) (f : Polynomial K) (J : K) : Prop where
  monic : f.Monic
  degree : f.natDegree = 12
  root : f.rootMultiplicity 0 = 11
  first : border P = f^3
  second : border Q = f^4
  jn : J ≠ 0
  equation : localJac 9 12 P Q = MvPolynomial.C J*x K^19

namespace Column
variable (h : Column P Q f J)
include h

theorem chart : Chart P Q 3 4 3 2 11 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    Double.Column.starts h.first h.monic.ne_zero h.root,
    Double.Column.starts h.second h.monic.ne_zero h.root,J,h.jn,h.equation⟩

theorem shape : ∃ β : K, β ≠ 0 ∧ f = X^11*(X-C β) := by
  obtain ⟨p,hp,hp'⟩ := order_factor h.monic.ne_zero 0
  rw [h.root,map_zero,sub_zero] at hp
  have hm := (monic_X_pow 11).of_mul_monic_left (show (_*p).Monic by rw [← hp]; exact h.monic)
  have hd := h.degree
  rw [hp,(monic_X_pow _).natDegree_mul hm,natDegree_X_pow] at hd
  refine ⟨-p.coeff 0,neg_ne_zero.mpr (by rwa [coeff_zero_eq_eval_zero]),?_⟩
  rw [map_neg,sub_neg_eq_add,← hm.eq_X_add_C (by omega),← hp]

theorem source : Source P Q 9 12 2 := ⟨J,h.equation⟩

variable [CharZero K] [IsAlgClosed K]

theorem tie : Tie P Q 3 4 11 1 4 := by
  have ht := h.chart
  obtain ⟨_,_,path,_,t⟩ := ht.forced (by decide +kernel)
    (by decide : Nat.Coprime 1 4) (by decide)
  obtain ⟨rfl,rfl⟩ := path.trivial ht (by decide)
  exact t

theorem form {β : K} (hf : f = X^11*(X-C β)) :
    EndForm 3 4 11 4 (initialCol P 1 4 33) (initialCol Q 1 4 44) (-β) (4*J) := by
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  have path : Shifts 3 4 2 11 (center 0 P) (center 0 Q) P Q := by rw [hc]; exact .refl
  have ht := h.tie.endForm (h.chart) path h.first h.second (n := 19) (by rw [hc,AlgHom.id_apply,AlgHom.id_apply]; exact h.equation)
    (g := X-C β) (by simpa using hf) (d := 1) rfl (by decide) rfl
  simpa using ht

theorem pole {T : Plane K} (hT : Piece P Q T R 36 40) (hb : border T = border P) : entry R 3 35 ≠ 0 := by
  obtain ⟨β,hβ,hf⟩ := h.shape
  obtain ⟨_,_,V,v,_,_,_,_,hh,_,hs,eq⟩ :=
    hT.at_root (r := 3) (m := 12) (hb.trans h.first) h.monic h.degree h.root (by decide) (by decide)
      (by decide) (by decide : 3 < 40)
  have hv : entry V 3 (3*(12-11)-1) = 0 := by
    by_contra hn
    obtain ⟨w,k,B,T,hk,hle,_,_,hb,hr,hn'⟩ := hh.local_pole (by decide) (by decide) hn
    have := hb.power_weight hk hr (by decide) hn' (h.source.single.centered w) (by omega)
    omega
  have hc : center (0:K) = AlgHom.id K (Plane K) := by
    ext i; fin_cases i <;> simp [center]
  rw [hc,AlgHom.id_apply,AlgHom.id_apply] at hs
  rw [hv,add_zero] at eq
  exact eq.trans_ne (value_nonzero hs (by decide) h.tie.first h.tie.second (h.form hf)
    (neg_ne_zero.mpr hβ) (mul_ne_zero (by norm_num) h.jn))

end Column

namespace Data
variable (h : Data γ P Q R f J)
include h

theorem column : Column P Q f J := ⟨h.monic,h.degree,h.root,h.first,h.second,h.jn,h.equation⟩

theorem shape : ∃ β : K, β ≠ 0 ∧ f = X^11*(X-C β) := h.column.shape

theorem source : Source P Q 9 12 2 := h.column.source

theorem shear {k : ℕ} (hk : 0 < k) (hu : k ≤ γ) (a : K) :
    Data γ (subst (x K) (shiftY k a) P) (subst (x K) (shiftY k a) Q)
      (subst (x K) (shiftY k a) R) f J :=
  ⟨h.toData.shear hk hu a,h.root⟩

variable [CharZero K] [IsAlgClosed K]

theorem tie : Tie P Q 3 4 11 1 4 := h.column.tie

theorem pole : entry R 3 35 ≠ 0 := h.column.pole (h.table.forward 40) rfl

end Data
end J2.Eleven
