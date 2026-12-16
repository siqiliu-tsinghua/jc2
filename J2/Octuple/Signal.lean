module

public import J2.Octuple.Eight

/-! # Leading coefficients of all ordinary moments at three eightfold roots -/

@[expose] public section
noncomputable section
namespace J2.Octuple
open Polynomial Residue Poles Eightfold Minors Hankel

variable {K : Type*} [Field K] {P Q G D U : Plane K} {f g : K[X]}
    {j k l m n : ℕ} {J z w : K} {μ : ℕ → K} {u a b c v : K} {T : ℕ → Plane K}

def Signal (P Q : Plane K) (z v : K) : Prop :=
  ∀ (j i : ℕ), i ≤ 3 → ∀ t, Value (center z P) (center z (y K^j*Q)) 16 30 i t →
     t = if i = 3 then z^j*v else 0

variable [CharZero K] [IsAlgClosed K]

theorem signal_law {F : K[X]} (h : Face 2 3 3 2 n P Q f J) (hz : f.rootMultiplicity z = 8)
    (hF : f = (X-C z)^8*F) (hn : F.eval z ≠ 0) :
    ∃ v, v ≠ 0 ∧ Signal P Q z v ∧ Angle.Law (3*J) (F.eval z) v := by
  have hc := h.chart hz (by decide)
  have ht := tie hc
  have hform := ht.endForm hc .refl h.first h.second (h.centered z) hF
    (d := 1) (by decide) (by decide) (by decide)
  obtain ⟨a,b,t,d,e,ha⟩ := Angle.representation hform hn
  obtain ⟨rows,hs⟩ := rows hform hn ha
  have hJ : (3:K)*J/1 ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) h.jn) one_ne_zero
  refine ⟨F.eval z*t,mul_ne_zero hn (hs.nonzero (by simpa using hJ)).1,?_,?_⟩
  case refine_2 => simpa using hs.law (by simpa using hJ)
  rintro j i hi v ⟨D,R,hR,hD,hr⟩
  have cz : center (0:K) = AlgHom.id K (Plane K) := by
    ext r; fin_cases r <;> simp [center]
  have ht' : Tie (center 0 (center z P)) (center 0 (center z Q)) 2 3 8 1 3 := by
    rwa [cz]
  have hd : (initialCol (center 0 (center z P)) 1 3 16).natDegree = 16 := by
    rw [cz]; exact hform.da
  rw [map_mul] at hR
  obtain ⟨x,hx,he⟩ := read_at ht' hd (j := 0) (by decide)
    (G := center z (y K^j)) (D := D) (g := slice R 15)
    (by rw [pow_zero,one_mul]; exact ⟨R,hR,rfl⟩) (by rwa [map_zero,sub_zero])
  rw [cz,AlgHom.id_apply,AlgHom.id_apply,border_center,map_pow,border_y,eval_comp,
    eval_add,eval_X,eval_C,zero_add,eval_pow,eval_X] at he
  have hu := trace0 hform hn ha rows he
  rw [← hr,← slice_coeff,← coeff_expand_mul (by decide : 0 < 3)]
  rcases hi.eq_or_lt with rfl|hl
  · rw [ite_eq_left rfl,show 3*3 = 9+0 by decide,hx.coeff,hu,mul_assoc]
  rw [ite_eq_right hl.ne]
  obtain ⟨S,hS,_⟩ := hx
  rw [hS]
  exact X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)

theorem signal (h : Face 2 3 3 2 n P Q f J) (hz : f.rootMultiplicity z = 8) :
    ∃ v, v ≠ 0 ∧ Signal P Q z v := by
  obtain ⟨F,hF,hn⟩ := order_factor h.monic.ne_zero z
  rw [hz] at hF
  obtain ⟨v,hv,hv',_⟩ := signal_law h hz hF hn
  exact ⟨v,hv,hv'⟩

structure Trio (f : K[X]) (z w u : K) : Prop where
  base : f.IsRoot 0
  distinct : [0,z,w,u].Nodup
  high : ∀ t ∈ [z,w,u], f.rootMultiplicity t = 8
  low : ∀ t, t ∉ [z,w,u] → f.rootMultiplicity t ≤ 1

theorem marked {B : Plane K} (h : Face 2 3 3 2 n P Q f J) (hs : Trio f z w u)
    (ha : Signal P Q z a) (hb : Signal P Q w b) (hc : Signal P Q u c)
    (t : Piece P (y K^j*Q) B D (2*n) 30) (hi : k ≤ 3) (he : border B = border P := by rfl) :
    entry D k (2*n-1) = if k = 3 then z^j*a+w^j*b+u^j*c else 0 := by
  have hh (v) (hv : 0 < f.rootMultiplicity v) (hr : v ∉ [z,w,u]) :
      Silent P (y K^j*Q) 2 (f.rootMultiplicity v) 30 k v := by
    have h₁ := hs.low v hr
    rw [show f.rootMultiplicity v = 1 by omega]
    rintro x ⟨B,T,ht,he,hx⟩
    by_contra hn
    have := ht.power_weight (by decide) he (by omega : k+2*6 < 30) (hx.trans_ne hn)
      ((h.source.multiple _).centered v) (by decide)
    omega
  obtain ⟨g,hg,hv⟩ := t.gather (he.trans h.first) h.monic h.degree hs.base (by decide) (by omega)
    hs.distinct (by intro t h₁; rw [hs.high t h₁]; decide) hh
  have hv' (t) (ht : t ∈ [z,w,u]) : Value (center t P) (center t (y K^j*Q)) 16 30 k (g t) := by
    simpa only [hs.high t ht] using hv t ht
  rw [← hg]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    ha _ _ hi _ (hv' _ (by simp)),hb _ _ hi _ (hv' _ (by simp)),hc _ _ hi _ (hv' _ (by simp))]
  split <;> simp [*,add_assoc]

omit [CharZero K] [IsAlgClosed K] in
private theorem three_det (a b c z w u : K) :
    (Matrix.of fun r s : Fin 3 =>
      z^(r.val+s.val)*a+w^(r.val+s.val)*b+u^(r.val+s.val)*c).det =
      a*b*c*(z-w)^2*(w-u)^2*(z-u)^2 := by
  rw [Matrix.det_fin_three]
  norm_num
  ring

theorem three_lead (h : Face 2 3 3 2 n P Q f J) (hs : Trio f z w u)
    (t : ∀ j, Residue.Table P (y K^j*Q) (T j) (2*n) (j+3*n) 4) :
    (principal (forward T (2*n)) 3).det.coeff 9 ≠ 0 := by
  obtain ⟨a,ha,sa⟩ := signal h (hs.high z (by simp))
  obtain ⟨b,hb,sb⟩ := signal h (hs.high w (by simp))
  obtain ⟨c,hc,sc⟩ := signal h (hs.high u (by simp))
  have ht (j : ℕ) : At 3 (forward T (2*n) j) (z^j*a+w^j*b+u^j*c) := by
    have he {k : ℕ} := marked (k := k) h hs sa sb sc ((t j).forward 30)
    have hd : X^3 ∣ forward T (2*n) j := by
      apply X_pow_dvd_iff.mpr
      intro k hk
      rw [forward,slice_coeff,he hk.le,ite_eq_right hk.ne]
    obtain ⟨g,hg⟩ := hd
    refine ⟨g,hg,?_⟩
    have hx : (forward T (2*n) j).coeff 3 = z^j*a+w^j*b+u^j*c := by
      rw [forward,slice_coeff,he le_rfl,ite_eq_left rfl]
    rwa [hg,← zero_add 3,coeff_X_pow_mul,coeff_zero_eq_eval_zero] at hx
  have he := At.det (r := fun _ : Fin 3 => 3) (s := fun _ => 0)
    (A := principal (forward T (2*n)) 3)
    (G := Matrix.of fun r s : Fin 3 => z^(r.val+s.val)*a+w^(r.val+s.val)*b+u^(r.val+s.val)*c)
    fun r s => ht (r.val+s.val)
  rw [three_det] at he
  have hn := hs.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hn
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_zero,add_zero]
    at he
  rw [show 9 = 3*3 by decide,he.coeff]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc)
    (pow_ne_zero _ (sub_ne_zero.mpr hn.2.1.1))) (pow_ne_zero _ (sub_ne_zero.mpr hn.2.2.1)))
    (pow_ne_zero _ (sub_ne_zero.mpr hn.2.1.2))

end J2.Octuple
