module

public import J2.Sixfold.Input

/-! # A quadratic change on the double cover, with variable probe radius -/

@[expose] public section
noncomputable section
namespace J2.Sixfold
open MvPolynomial Residue Cover OneForty TwoRoots

variable {K : Type*} [Field K] {P S₀ : Plane K} {a t u c d : K} {b p e m n : ℕ}

def out (a t u : K) (e : ℕ) (P : Plane K) := change a t u (back 2 (e*14) P)

def horiz (b p : ℕ) (a u : K) : Plane K := C a + (x K^b)^2 * (C u + x K^p*y K)
def vert (b p : ℕ) (a u : K) : Plane K :=
  -C (a^2)⁻¹*(2*C a*y K+x K^(b*2-p)*(C u+x K^p*y K)^2)
def test (b p : ℕ) (a t u : K) := horiz b p a u + C t*x K^b

theorem identity (ha : a ≠ 0) (hp : p < b*2) (u : K) :
    (x K^b)^2*(x K^p*vert b p a u + C (β a u)) + C (a^2)⁻¹*horiz b p a u^2 = 1 := by
  have hi : C (a^2)⁻¹*C a^2 = (1:Plane K) := by
    rw [← map_pow,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ ha),map_one]
  have he : x K^p*x K^(b*2-p) = (x K^b)^2 := by
    rw [← pow_add,← pow_mul,Nat.add_sub_of_le hp.le]
  simp only [vert,β,horiz,map_mul,map_neg,map_ofNat]
  linear_combination hi - C (a^2)⁻¹*(x K^b)^2*(C u+x K^p*y K)^2*he

theorem eval_out (h : Cyclic P 2 e) (ha : a ≠ 0) (hp : p < b*2) (t u : K) :
    readAt (dir b (-(p:ℤ))) (change a t u (back 2 e P)) (horiz b p a u) (vert b p a u) =
      ((embed K (x K)^b)^e)⁻¹*embed K (subst (x K^b) (test b p a t u) P) := by
  have hb : b ≠ 0 := by omega
  have hn : test b p a t u ≠ 0 := by
    intro he
    have hh := congrArg border he
    simp [test,horiz,ha,hb] at hh
  have hu := sx_ne K
  have hs := (map_ne_zero_iff _ (inj K)).mpr hn
  rw [readAt,dir_zero,dir_one,zpow_neg,zpow_natCast,neg_neg,zpow_natCast,
    change,at_subst,map_add,at_x,at_C,offset,map_add,map_add,at_y,at_C,map_mul,
    at_C,map_pow,at_x,map_subst,map_pow]
  have h₁ : (embed K (x K)^b)⁻¹ * embed K (horiz b p a u)+base K t =
      embed K (test b p a t u)/embed K (x K)^b := by
    simp only [test,map_add,map_mul,map_pow,base,RingHom.comp_apply]
    field_simp
  have h₂ : embed K (x K)^p*embed K (vert b p a u)+base K (β a u)+
      base K (a^2)⁻¹*((embed K (x K)^b)⁻¹ * embed K (horiz b p a u))^2 =
      ((embed K (x K)^b)^2)⁻¹ := by
    have hv := congrArg (embed K) (identity ha hp u)
    simp only [map_add,map_mul,map_pow,map_one] at hv
    simp only [base,RingHom.comp_apply]
    field_simp
    simp only [one_div]
    linear_combination hv
  rw [h₁,h₂,h.back_at _ (pow_ne_zero _ hu) hs]

theorem eval_zoom (h : Cyclic P 2 e) (ha : a ≠ 0) (hp : p < b*2) (hn : n+m = b*e)
    (hz : zoom (b*2+p) b (near a t u P) = x K^m * S₀) :
    readAt (dir b (-(p:ℤ))) (change a t u (back 2 e P)) (horiz b p a u) (vert b p a u) =
      embed K (x K)^(-(n:ℤ))*embed K S₀ := by
  have hu := sx_ne K
  have hs : subst (x K^b) (test b p a t u) P = x K^m*S₀ := by
    rw [← hz]
    simp only [test,horiz,zoom,near,subst_subst,map_add,map_mul,map_pow,
      subst_x,subst_y,subst_C,pow_add,pow_mul]
    congr 2
    ring
  rw [eval_out h ha hp,hs,map_mul,map_pow,← pow_mul,← hn,pow_add,zpow_neg,zpow_natCast]
  field_simp

structure Read (F S : Plane K) (b p n : ℕ) (a : K) : Prop where
  bound : Bound (dir b (-(p:ℤ))) F n
  coeff : ∀ i j : ℕ, wt (dir b (-(p:ℤ))) (idx i j) = n →
    (border S).coeff j = entry F i j*a^i*(-(a^2)⁻¹*(2*a))^j

theorem read_cover [CharZero K] (h : Cyclic P 2 e) (ha : a ≠ 0) (hp : p < b*2)
    (hn : n+m = b*e) (hz : zoom (b*2+p) b (near a t u P) = x K^m * S₀) :
    Read (change a t u (back 2 e P)) S₀ b p n a := by
  have hb : b ≠ 0 := by omega
  have hu : border (horiz b p a u) = Polynomial.C a := by simp [horiz,hb]
  have hv : border (vert b p a u) = Polynomial.C (-(a^2)⁻¹*(2*a))*Polynomial.X := by
    norm_num [vert,show b*2-p ≠ 0 by omega,map_ofNat]
    ring
  have hw : dir b (-(p:ℤ)) 0 ≠ 0 := by simp [hb]
  have he := eval_zoom h ha hp hn hz
  have h₁ := probe_bound hw ha (by simp [ha]) hu hv he
  refine ⟨h₁,fun i j ht => ?_⟩
  have hc := probe_coeff h₁ hw hu hv ht
  rw [probe_clear h₁ le_rfl he,sub_self,Int.toNat_zero,pow_zero,one_mul] at hc
  exact hc

theorem Side.read [CharZero K] (h : Side P e a c d) (ha : a ≠ 0) (hp : p < b*2)
    (hn : n+m = b*(e*14)) (hz : zoom (b*2+p) b (near a t u P) = x K^m * S₀) :
    Read (out a t u e P) S₀ b p n a :=
  read_cover h.cover ha hp hn hz

end J2.Sixfold
