module

public import J2.GD.Local
public import J2.GD.Flux.Zero

/-!
# Obstructions at a light center

For ck < E a first side with several distinct roots can occur only
after the area exponent becomes negative. Its denominator, at least
one root order and the first integral pole then pass a finite test.
-/

@[expose] public section
noncomputable section
open MvPolynomial
namespace J2
open Residue

variable {K : Type*} [Field K] {P Q : Plane K} {f : Polynomial K} {J : K}

section
variable [CharZero K] {a b A E F : ℤ} {i : ℕ}

theorem Layer.positive (h : Layer a b E P A f) (hb : 0 < b) (ha : 0 < A)
    (hf : 0 < f.natDegree) (hn : J ≠ 0)
    (hj : localJac E F P Q = C J*x K^i) (he : a < b*(E+F-i)) :
    ∃ S, Clock (b*(E+F-i)-a).toNat A.toNat f S (-(b:K)) ∧
      b ∣ a*((S.natDegree:ℤ)-1) := by
  have hq : Q ≠ 0 := by
    intro hq
    simp only [hq,localJac,radial,map_zero,mul_zero,sub_zero] at hj
    exact mul_ne_zero (C_ne_zero.mpr hn) (pow_ne_zero _ (X_ne_zero _)) hj.symm
  obtain ⟨B,g,k⟩ := layer_exists a b F hq
  have hl : Layer a b (E+F) (localJac E F P Q) (b*(E+F-i)) (Polynomial.C J) := by
    have hx := (layer_x_pow (K := K) a b i).C_mul hn
    rw [hj]
    constructor <;> rw [show b*(E+F-i)-b*(E+F) = 0-b*i by ring]
    · exact hx.top
    · rw [hx.row,mul_one]
  apply local_eliminate h k hl hb ha (sub_pos.mpr he) hf
  simp [RowRel]

end

namespace GD

/-- Possible integral poles at a proper split, allowing the distinguished
root at zero as well as cyclic orbits of nonzero roots. -/
def lightTestBefore (E c k L : ℕ) : Bool :=
  (List.range (k+1)).any fun b =>
    (List.range (b*L/k+1)).any fun a =>
      decide (0 < b ∧ b*c < a ∧ a*k < b*L ∧ Nat.Coprime a b) &&
      (List.range k).any fun n =>
        decide (0 < n ∧ (b*n ≤ k ∨ n ≡ k [MOD b]) ∧ b*E-a*k ∣ (a-b*c)*n)

def lightTest (E c k : ℕ) := lightTestBefore E c k E

variable {E F c k a b n L : ℕ}

theorem light_hit (hb : 0 < b) (hc : b*c < a) (hl : a*k < b*L)
    (hco : Nat.Coprime a b) (hw : b ≤ k)
    (hn : 0 < n) (hn' : n < k) (ho : b*n ≤ k ∨ n ≡ k [MOD b])
    (hd : b*E-a*k ∣ (a-b*c)*n) : lightTestBefore E c k L = true := by
  have ha := (Nat.le_div_iff_mul_le (hb.trans_le hw)).mpr hl.le
  simp only [lightTestBefore,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨b,by omega,a,by omega,⟨hb,hc,hl,hco⟩,n,hn',hn,ho,hd⟩

variable [CharZero K] [IsAlgClosed K]

theorem unit_full_of {W : Plane K} (h : Split P P (front P k a b) 1 1 k a b) (hp : Starts P k)
    (hb : Bound (inward a b) P (-((a:ℤ)*k))) (hk : 0 < k) (ha : 0 < a) (hb' : 0 < b)
    (hl : a*k < b*E) (hc : c*k < E)
    (hj : localJac E F P Q = x K^(E+F-c)*W) (hn : (border W).eval 0 ≠ 0)
    (ht : b*c < a → ∀ z : K, 0 < (col (front P k a b)).rootMultiplicity z →
      (col (front P k a b)).rootMultiplicity z < k →
      b*E-a*k ∣ (a-b*c)*(col (front P k a b)).rootMultiplicity z → False) :
    ∃ z : K, (col (front P k a b)).rootMultiplicity z = k := by
  have hle := (Nat.le_mul_of_pos_right c hk).trans hc.le
  have he : (E:ℤ)+F-↑(E+F-c:ℕ) = c := by omega
  have hA : (b:ℤ)*E + -((a:ℤ)*k) = ↑(b*E-a*k:ℕ) := by
    rw [Nat.cast_sub hl.le,Nat.cast_mul,Nat.cast_mul,sub_eq_add_neg]
  have hL := layer_of_top (hp.top hb) E
  rw [hA] at hL
  have hp' := Nat.cast_pos (α := ℤ) |>.mpr (Nat.sub_pos_of_lt hl)
  have hd := h.degree hb'
  have hd' := hk.trans_eq hd.symm
  have hlayer := unit_layer ha hb' hn hj
  have hq : Q ≠ 0 := by
    intro hh
    have hz := hlayer.top.nonzero
    simp [hh,localJac,J2.radial] at hz
  obtain ⟨B,g,hg⟩ := layer_exists a b F hq
  rcases lt_trichotomy a (b*c) with hlt|heq|hgt
  · obtain ⟨S,hS,_⟩ := local_eliminate hL hg hlayer (Nat.cast_pos.mpr hb') hp'
      (sub_pos.mpr (show (a:ℤ) < b*((E:ℤ)+F-↑(E+F-c:ℕ)) by rw [he]; exact_mod_cast hlt))
      hd' (by simp [RowRel])
    rw [he,← Nat.cast_mul,← Nat.cast_sub hlt.le,Int.toNat_natCast,Int.toNat_natCast] at hS
    suffices S.natDegree ≤ 1 by
      obtain ⟨z,hz⟩ := hS.linear_root hd' this
      exact ⟨z,hz.trans hd⟩
    by_contra! hdeg
    have hh := hS.degree hd' hdeg
    have hu := Nat.mul_lt_mul_of_pos_left hc hb'
    unfold front at hd
    rw [hd,Nat.sub_mul,mul_assoc b c] at hh
    have hv := Nat.le_mul_of_pos_right (b*E-a*k) (by omega : 0 < S.natDegree)
    omega
  · have hi : a+b*(E+F-c)-a*k = b*E-a*k+b*F := by
      have := Nat.mul_le_mul_left b hle
      rw [Nat.mul_sub,Nat.mul_add]; omega
    have hj' := unit_zoom hb hl.le (by rw [Nat.mul_sub,Nat.mul_add]; omega) hj
    rw [hi] at hj'
    have hbr := hb.border_reindex 1
    obtain ⟨z,hz⟩ := full_of_unit (by rw [hbr]; exact hd') hj'
      (by rw [map_mul,border_C,zoom_border ha hb',← map_mul])
      (mul_ne_zero (Nat.cast_ne_zero.mpr hb'.ne') hn)
    rw [hbr] at hz
    exact ⟨z,hz.trans hd⟩
  · obtain ⟨N,D,hm,_⟩ := eliminate hL hg hlayer (Nat.cast_pos.mpr hb') hp'
      (sub_neg.mpr (show (b:ℤ)*((E:ℤ)+F-↑(E+F-c:ℕ)) < a by rw [he]; exact_mod_cast hgt))
      hd' (by simp [RowRel])
    rw [neg_sub] at hm
    rw [he,← Nat.cast_mul,← Nat.cast_sub hgt.le,Int.toNat_natCast,Int.toNat_natCast] at hm
    by_contra! hno
    obtain ⟨z,hz,hdv⟩ := hm.integral (by rw [hd]; exact hno)
    have hle' := (order_le_degree _ z).trans_eq hd
    exact ht hgt z hz (lt_of_le_of_ne hle' (hno z)) hdv

theorem unit_full {W : Plane K} (h : Split P P (front P k a b) 1 1 k a b) (hp : Starts P k)
    (hb : Bound (inward a b) P (-((a:ℤ)*k))) (hk : 0 < k) (ha : 0 < a) (hb' : 0 < b)
    (hco : Nat.Coprime a b) (hl : a*k < b*E) (hc : c*k < E)
    (hj : localJac E F P Q = x K^(E+F-c)*W) (hn : (border W).eval 0 ≠ 0)
    (cut : a*k < b*L) (ht : lightTestBefore E c k L = false) :
    ∃ z : K, (col (front P k a b)).rootMultiplicity z = k := by
  apply unit_full_of h hp hb hk ha hb' hl hc hj hn
  intro hgt z hz hle hdv
  have hh := light_hit hb' hgt cut hco (h.width ha hb' hco) hz hle (h.root_options hco hb' z) hdv
  simp [ht] at hh

/-- Lower by translations whenever a proper integral pole is excluded at every step. -/
theorem unit_until_of {W : Plane K} (hp : Starts P k) (hk : 0 < k) (hc : c*k < E)
    (hj : localJac E F P Q = x K^(E+F-c)*W) (hn : (border W).eval 0 ≠ 0)
    (hL : L ≤ E) (ht : ∀ {U V T : Plane K} {a b : ℕ}, Starts U k → border V = border Q →
      localJac E F U V = x K^(E+F-c)*T → (border T).eval 0 ≠ 0 →
      Split U U (front U k a b) 1 1 k a b → Bound (inward a b) U (-((a:ℤ)*k)) →
      0 < a → 0 < b → Nat.Coprime a b → a*k < b*L → b*c < a →
      ∀ z : K, 0 < (col (front U k a b)).rootMultiplicity z →
      (col (front U k a b)).rootMultiplicity z < k →
      b*E-a*k ∣ (a-b*c)*(col (front U k a b)).rootMultiplicity z → False) :
    ∃ U, Shifts 1 1 E k P P U U ∧ Starts U k ∧
       Bound (inward L k) U (-((L:ℤ)*k)) := by
  have he : 0 < E := by omega
  suffices ∀ {U V T : Plane K} {l : ℕ}, Starts U k → Shifts 1 1 E k P P U U →
      border V = border Q → localJac E F U V = x K^(E+F-c)*T → (border T).eval 0 ≠ 0 →
      (∀ a b : ℕ, 0 < a → 0 < b → Wide (front U k a b) → b*l < a) →
      ∃ W, Shifts 1 1 E k P P W W ∧ Starts W k ∧
        Bound (inward L k) W (-((L:ℤ)*k)) from
    this (l := 0) hp .refl rfl hj hn (by simp; intros; assumption)
  intro U V T l hu path hq hj' hT hv
  induction hd : E-l using Nat.strong_induction_on generalizing U V T l with
  | h n ih =>
    obtain ⟨a,b,ha,hb,hl,hw,hr⟩ := slope hu hk he
    rcases le_or_gt (b*L) (a*k) with hle|cut
    · exact ⟨U,path,hu,weaken hw hb (by rw [mul_comm L,mul_comm k]; exact hle)⟩
    have hlt := cut.trans_le (Nat.mul_le_mul_left b hL)
    obtain ⟨hco,hwide⟩ := hr hlt
    have hs : Split U U (front U k a b) 1 1 k a b := by
      refine ⟨hwide.ne,homogeneous_face _ _ _,hwide,hu.front_height ha b,1,1,
        one_ne_zero,one_ne_zero,?_⟩
      simp
    obtain ⟨z,hz⟩ := unit_full_of hs hu hw hk ha hb hlt hc hj' hT
      (ht hu hq hj' hT hs hw ha hb hco cut)
    have heq := hs.integer hb hco hk hz
    subst b
    rw [one_mul] at hlt
    have ha' := (Nat.le_mul_of_pos_right a hk).trans_lt hlt
    have h₁ := hv a 1 ha hb hwide
    rw [one_mul] at h₁
    have tt : Tie U U 1 1 k a 1 :=
      ⟨ha,hb,hco,by simpa only [one_mul] using hw,by simpa only [one_mul] using hw,
        Or.inl (by simpa only [one_mul] using hwide)⟩
    have hp' := hu.shift (show border (shiftY a z) = Polynomial.X by simp [shiftY,ha.ne'])
    have hh : localJac E F (subst (x K) (shiftY a z) U) (subst (x K) (shiftY a z) V) =
        x K^(E+F-c)*subst (x K) (shiftY a z) T := by
      rw [localJac_subst_y,hj']; simp [shiftY,y]
    refine ih (E-a) (by omega) hp' (path.push tt ha' hs hz)
      (by simp [border_subst,shiftY,ha.ne',hq]) hh (by simpa [border_subst,shiftY,ha.ne'] using hT) (l := a) ?_ rfl
    intro a' b' ha'' hb'' hh'
    obtain ⟨hb₀,hh₀⟩ := shiftY_front hw z
    exact hh'.after ha'' hb'' hb₀ (hh₀.symm ▸ hs.translate hz)

/-- In the absence of a possible integral pole, translations suffice
up to the prescribed height L/k. -/
theorem unit_until {W : Plane K} (hp : Starts P k) (hk : 0 < k) (hc : c*k < E)
    (hj : localJac E F P Q = x K^(E+F-c)*W) (hn : (border W).eval 0 ≠ 0)
    (hL : L ≤ E) (ht : lightTestBefore E c k L = false) :
    ∃ U, Shifts 1 1 E k P P U U ∧ Starts U k ∧
       Bound (inward L k) U (-((L:ℤ)*k)) := by
  apply unit_until_of hp hk hc hj hn hL
  intro U V T a b _ _ _ _ hs _ ha hb hco cut hgt z hz hle hdv
  have hh := light_hit hb hgt cut hco (hs.width ha hb hco) hz hle (hs.root_options hco hb z) hdv
  simp [ht] at hh

theorem unit_lower {W : Plane K} (hp : Starts P k) (hk : 0 < k) (hc : c*k < E)
    (hj : localJac E F P Q = x K^(E+F-c)*W) (hn : (border W).eval 0 ≠ 0)
    (ht : lightTest E c k = false) :
    ∃ U, Shifts 1 1 E k P P U U ∧ Starts U k ∧
       Bound (inward E k) U (-((E:ℤ)*k)) :=
  unit_until hp hk hc hj hn le_rfl ht

theorem light_full (h : Split P P (front P k a b) 1 1 k a b) (hp : Starts P k)
    (hb : Bound (inward a b) P (-((a:ℤ)*k))) (hk : 0 < k) (ha : 0 < a) (hb' : 0 < b)
    (hco : Nat.Coprime a b) (hl : a*k < b*E) (hc : c*k < E)
    (hj : localJac E F P Q = C J*x K^(E+F-c)) (hn : J ≠ 0)
    (ht : lightTest E c k = false) :
    ∃ z : K, (col (front P k a b)).rootMultiplicity z = k :=
  unit_full h hp hb hk ha hb' hco hl hc (hj.trans (mul_comm _ _)) (by simpa) hl ht

theorem light_lower (hp : Starts P k) (hk : 0 < k) (hc : c*k < E)
    (hj : localJac E F P Q = C J*x K^(E+F-c)) (hn : J ≠ 0)
    (ht : lightTest E c k = false) :
    ∃ U, Shifts 1 1 E k P P U U ∧ Starts U k ∧
       Bound (inward E k) U (-((E:ℤ)*k)) :=
  unit_lower hp hk hc (hj.trans (mul_comm _ _)) (by simpa) ht

end GD
end J2
