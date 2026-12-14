module

public import J2.TwoForty.Triple.Point
public import J2.Residue.SelectRational
public import J2.Residue.RationalSharp
public import J2.Residue.CarryPowers

/-! # Selecting the triple root in the first three powers of the quotient -/

@[expose] public section
noncomputable section
namespace J2.TwoForty.First
open MvPolynomial Residue Poles

variable {K : Type*} [Field K] {P Q G W : Plane K} {z α β J v : K}
    {f : Polynomial K} {p q i j k d : ℕ}

namespace Point

variable (h : Point P Q J f z α β)
include h

open Polynomial in
theorem select [CharZero K] [IsAlgClosed K] (hp : 0 < p) (hm : p ≤ 3)
    (hi : j < 8*p+8) (hh : AtIndex ((inner 12 P)^p) (W*(inner 16 Q)^p) (p*12) 200 j v) :
    Value ((stage z α β 12 P)^p)
      (Residue.slide α β (center z W)*(stage z α β 16 Q)^p) (p*9) 200 j v := by
  obtain ⟨B,R,hw,hr⟩ := hh
  have hd : (border ((inner 12 P)^p)).natDegree = p*12 := by
    rw [map_pow,h.first,natDegree_pow,natDegree_pow,h.degree]
  have hn := pow_ne_zero 3 h.ne
  obtain ⟨a,ha,he⟩ := hw.border_scalar hd
    (by rw [map_pow,h.first]; exact pow_ne_zero p hn) (by decide)
  have ho (t : K) : (border B).rootMultiplicity t = p*(3*f.rootMultiplicity t) := by
    rw [← order_pow h.ne,← order_pow hn,← h.first,← map_pow,he,
      rootMultiplicity_mul (mul_ne_zero hw.monic.border_ne (C_ne_zero.mpr ha)),
      rootMultiplicity_C,add_zero]
  have hs := ((h.src.power p).denominator hp).multiply W
  have ht := hw.select_rational (k := p*9) (z := z) (by rw [ho,h.root])
    (by omega) (by omega) (by omega : j+2*(p*24) < 200) hs (by
      intro t ht ht'
      have hh := Cover.two_orders h.ne ht
      rw [h.root,h.degree] at hh
      rw [ho] at ht' ⊢
      have ho' : f.rootMultiplicity t = 1 := by
        have : f.rootMultiplicity t ≠ 0 := by intro he; simp [he] at ht'
        omega
      rw [ho']
      rcases (show p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl|rfl|rfl <;> constructor <;> omega)
  rw [hr] at ht
  simpa only [map_mul,map_pow,stage] using ht.slide (by omega) α β

theorem low (hp : 0 < p) (hm : p ≤ 3) (hk : k ≤ 3)
    (hv : Value (P^p) (G*Q^p) (p*12) 512 i v) (hn : v ≠ 0)
    (hg : x K^k ∣ zoom 1 1 G) : 4*p+1+k ≤ i := by
  have hd : x K^(k+16*p) ∣ zoom 1 1 (G*Q^p) := by
    rw [map_mul,map_pow,zoom_eq (m := 16) h.hq,mul_pow,← pow_mul,pow_add]
    exact mul_dvd_mul hg (dvd_mul_right _ _)
  have hh : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) P (-(↑(1:ℕ)*(↑(12:ℕ):ℤ))) := h.hp
  have ht := hv.zoom_min hn (by omega) (by decide) (by decide)
    (hh.inward_power p) hd (by omega)
  omega

theorem read [CharZero K] [IsAlgClosed K] (hp : 0 < p) (hm : p ≤ 3) (hk : k ≤ 3)
    (hv : Value (P^p) (G*Q^p) (p*12) 512 i v) (hg : zoom 1 1 G = x K^k*W)
    (hi : j+4*p+1+k = i) (hj : i < 12*p+9+k) :
    Value ((stage z α β 12 P)^p)
      (Residue.slide α β (center z W)*(stage z α β 16 Q)^p) (p*9) 200 j v := by
  have ht : zoom 1 1 (G*Q^p) = x K^(k+16*p)*(W*(inner 16 Q)^p) := by
    rw [map_mul,map_pow,zoom_eq (m := 16) h.hq,hg,mul_pow,← pow_mul,pow_add,mul_mul_mul_comm]
    rfl
  have hh : Bound (inward ↑(1:ℕ) ↑(1:ℕ)) P (-(↑(1:ℕ)*(↑(12:ℕ):ℤ))) := h.hp
  apply h.select hp hm (by omega)
  have hx := hv.zoom_to (by omega) (by decide) (by decide) (hh.inward_power p)
    ht (j := j) (M := 200) (by omega) (by omega)
  have he : Cluster.focus 1 1 (p*12) (P^p) = (inner 12 P)^p := by
    rw [Cluster.focus,Nat.cast_one,one_mul,Nat.cast_mul,← mul_neg]
    exact (show Bound (inward 1 1) P (-↑(12:ℕ)) from h.hp).reindex_pow 1 p
  rwa [he] at hx

omit h in
theorem factor {L : Plane K} (hg : zoom 1 1 G = x K^k*W)
    (hw : view z α β G = x K^(2*k+d)*L) :
    zoom 5 2 (Residue.slide α β (center z W)) = x K^d*L := by
  apply mul_left_cancel₀ (pow_ne_zero (2*k) (X_ne_zero 0 : x K ≠ 0))
  rw [pow_add,mul_assoc] at hw
  rw [← hw]
  simp only [view,AlgHom.comp_apply,hg,map_mul,map_pow]
  simp only [center,Residue.slide,zoom,subst_x,← pow_mul]

theorem weight {L : Plane K} (hg : zoom 1 1 G = x K^k*W)
    (hw : view z α β G = x K^(2*k+d)*L) (p : ℕ) :
    zoom 5 2 (Residue.slide α β (center z W)*(stage z α β 16 Q)^p) =
      x K^(d+60*p)*(L*(corner z α β 16 12 Q)^p) := by
  have ht : Bound (inward 5 2) (stage z α β 16 Q) (-↑(60:ℕ)) := h.tie.second
  rw [map_mul,map_pow,factor hg hw,zoom_eq ht,mul_pow,← pow_mul,pow_add,mul_mul_mul_comm]
  rfl

variable [CharZero K] [IsAlgClosed K]

theorem visible (hp : 0 < p) (hm : p ≤ 3) (hk : k ≤ 3) (hd : d ≤ 15)
    (hv : Value (P^p) (G*Q^p) (p*12) 512 i v) (hn : v ≠ 0)
    (hg : x K^k ∣ zoom 1 1 G) (hw : x K^(2*k+d) ∣ view z α β G)
    (hj : i < 12*p+9+k) : 23*p+7+(2*k+d) ≤ 2*i := by
  have hi := h.low hp hm hk hv hn hg
  obtain ⟨W,hw'⟩ := hg
  obtain ⟨L,hl⟩ := hw
  have ht := h.read hp hm hk hv hw' (j := i-(4*p+1+k)) (by omega) hj
  have hh := ht.zoom_min hn (by omega) h.tie.ap h.tie.bp
    (h.tie.first.inward_power p) (show x K^(d+60*p) ∣ _ from ⟨_,h.weight hw' hl p⟩) (by omega)
  omega

theorem leading {L : Plane K} (hk : k ≤ 3) (hd : d ≤ 15)
    (hv : Value P (G*Q) 12 512 i v) (hg : x K^k ∣ zoom 1 1 G)
    (hw : view z α β G = x K^(2*k+d)*L) (hi : 30+(2*k+d) = 2*i)
    (hj : i < 21+k) :
    ∃ R : Polynomial K, R.degree < 9 ∧
      R.coeff 8 = v*(border (corner z α β 12 9 P)).coeff 9 ∧
      border (corner z α β 12 9 P) ∣ border L*border (corner z α β 16 12 Q)-R := by
  obtain ⟨W,hw'⟩ := hg
  have ht := h.read (p := 1) (by decide) (by decide) hk
    (i := i) (v := v) (by simpa using hv) hw' (j := i-(5+k)) (by omega) hj
  have hx := ht.zoom_to (by decide) h.tie.ap h.tie.bp
    (h.tie.first.inward_power 1) (h.weight hw' hw 1) (M := 1) (j := 0) (by omega) (by omega)
  simp only [pow_one,one_mul] at hx
  obtain ⟨u,g⟩ := h.form
  obtain ⟨R,hr,he,hdiv⟩ := hx.read_zero (by decide) (by decide) g.da
  exact ⟨R,hr,he,by rw [map_mul] at hdiv; exact hdiv⟩

open Polynomial in
theorem scaled {L : Plane K} {t : K} {A : Polynomial K} (hk : k ≤ 3) (hd : d ≤ 15)
    (hv : Value P (G*Q) 12 512 i 0) (hg : x K^k ∣ zoom 1 1 G)
    (hw : view z α β G = x K^(2*k+d)*L) (hi : 30+(2*k+d) = 2*i)
    (hj : i < 21+k) (ht : t ≠ 0) (he : border L = Polynomial.C t*A) :
    ∃ R : Polynomial K, R.degree < 9 ∧ R.coeff 8 = 0 ∧
      border (corner z α β 12 9 P) ∣ A*border (corner z α β 16 12 Q)-R := by
  obtain ⟨R,hr,he',hdiv⟩ := h.leading hk hd hv hg hw hi hj
  rw [zero_mul] at he'
  refine ⟨Polynomial.C t⁻¹*R,by rwa [degree_C_mul (inv_ne_zero ht)],by rw [Polynomial.coeff_C_mul,he',mul_zero],?_⟩
  rw [he,mul_assoc] at hdiv
  simpa only [mul_sub,← mul_assoc,← map_mul,inv_mul_cancel₀ ht,map_one,one_mul] using
    dvd_mul_of_dvd_right hdiv (Polynomial.C t⁻¹)

theorem third {L : Plane K} {t : K} (hv : Value P (G*Q) 12 512 18 0)
    (hg : x K ∣ zoom 1 1 G) (hw : view z α β G = x K^6*L) (he : border L = Polynomial.C t) :
    t = 0 := by
  by_contra hn
  obtain ⟨R,hr,h₀,hdiv⟩ := h.scaled (k := 1) (d := 4) (by decide) (by decide)
    hv (by simpa using hg) hw rfl (by decide) hn (A := 1) (by rwa [mul_one])
  obtain ⟨u,g⟩ := h.form
  exact First.nonzero g (mul_ne_zero (by norm_num) h.jn) hr h₀ (by rwa [one_mul] at hdiv)

theorem fourth {L : Plane K} {t : K} (hv : Value P (G^2*Q) 12 512 22 0)
    (hg : x K ∣ zoom 1 1 G) (hw : view z α β G = x K^7*L)
    (ht : t ≠ 0) (he : border L = Polynomial.C t*Polynomial.X) :
    ∃ u, EndForm 3 4 3 4 (border (corner z α β 12 9 P)) (border (corner z α β 16 12 Q))
      u (2*J) := by
  obtain ⟨R,hr,h₀,hdiv⟩ := h.scaled (k := 2) (d := 10) (by decide) (by decide)
    hv (by rw [map_pow];exact pow_dvd_pow_of_dvd hg 2)
    (L := L^2) (by rw [map_pow,hw,mul_pow,← pow_mul]) rfl (by decide)
    (pow_ne_zero 2 ht) (A := Polynomial.X^2) (by rw [map_pow,he,mul_pow,map_pow])
  obtain ⟨u,g⟩ := h.form
  exact ⟨u,First.step_four g (mul_ne_zero (by norm_num) h.jn) hr h₀ hdiv⟩

end Point

end J2.TwoForty.First
