module

public import J2.Twin.Side
public import J2.Twin.Input

/-! # The second group of ten roots, with its common sign fixed by the parent -/

@[expose] public section
noncomputable section
namespace J2.Twin
open MvPolynomial Poles Residue

variable {K : Type*} [Field K] {P Q H U V T : Plane K} {f g : Polynomial K}
    {α J : K} {a b d e r k : ℕ}

abbrev child (a b k : ℕ) (P : Plane K) :=
  reindex (inward a b) (-((a:ℤ)*k)) 1 P

structure Away (P Q U V T : Plane K) (g : Polynomial K) (α J : K) (a b d e k : ℕ) : Prop where
  ap : 0 < a
  bp : 0 < b
  hp : Bound (inward a b) U (-((a:ℤ)*↑(10:ℕ)))
  hq : Bound (inward a b) V (-((a:ℤ)*↑(15:ℕ)))
  path : Shifts 2 3 5 5 (center (-1) P) (center (-1) Q) U V
  carry : Carry (center (-1) P) (center (-1) Q) U V α T
  side : Side (child a b 10 U) (-(child a b 15 V)) g (-(b:K)*J) d e
  cap : ∀ z, g.rootMultiplicity z ≤ k

open Polynomial in
theorem base_away : base K = (Polynomial.X-Polynomial.C (-1))^5*Polynomial.X^5 := by
  simp only [base,map_neg,map_one,sub_neg_eq_add]
  ring

structure Mothers (P Q : Plane K) (J : K) (D c : ℕ) : Prop where
  pos : 0 < D
  heavy : D < c*5
  bound : c ≤ (2+3)*D
  first : border P = base K^2
  second : border Q = base K^3
  jn : J ≠ 0
  eqn : localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) P Q = C J*x K^((2+3)*D-c)

variable {D c : ℕ}

theorem Front.mothers (h : Front P Q f J) : Mothers P Q J 10 5 :=
  ⟨by decide,by decide,by decide,h.first,h.second,h.jn,h.eqn⟩

theorem Mothers.right (h : Mothers P Q J D c) :
    Chart (center (-1) P) (center (-1) Q) 2 3 D c 5 := by
  classical
  have hs : (base K).rootMultiplicity (-1) = 5 := by
    rw [base_away,Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)) (Polynomial.monic_X_pow _).ne_zero),
      order_pow (Polynomial.X_sub_C_ne_zero _),Polynomial.rootMultiplicity_X_sub_C,
      ite_eq_left rfl,Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])]
  have hn := mt (Polynomial.comp_X_add_C_eq_zero_iff (t := (-1:K))).mp base_monic.ne_zero
  have he : ((base K).comp (Polynomial.X+Polynomial.C (-1))).rootMultiplicity 0 = 5 := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree,map_zero,add_zero,Polynomial.comp_X,
      ← Polynomial.rootMultiplicity_eq_natTrailingDegree,hs]
  refine ⟨by decide,by decide,by decide,h.pos,h.heavy,h.bound,
    Double.Column.starts ?_ hn he,Double.Column.starts ?_ hn he,J,h.jn,?_⟩
  · rw [border_center,h.first,Polynomial.pow_comp]
  · rw [border_center,h.second,Polynomial.pow_comp]
  · rw [center,localJac_subst_y,h.eqn]
    simp [y]

theorem Front.right (h : Front P Q f J) :
    Chart (center (-1) P) (center (-1) Q) 2 3 10 5 5 :=
  h.mothers.right

open Polynomial in
theorem normalized {p : K} (hp : Bound (inward a b) U (-((a:ℤ)*↑(r*5:ℕ))))
    (hb : 0 < b) (hf : front U (r*5) a b = MvPolynomial.C p*H^r)
    (hn : col H ≠ 0) (hd : (col H).natDegree = 5)
    (hu : border U = border (center (-1) P)) (he : border P = base K^r) :
    border (child a b (r*5) U) = Polynomial.C ((-1:K)^r)*(GD.unitLeading (col H))^r := by
  have ht := hp.initial_top hb
  have hc : border (child a b (r*5) U) = Polynomial.C (p*(col H).leadingCoeff^r)*(GD.unitLeading (col H))^r := by
    rw [child,hp.border_reindex]
    change col (front _ _ _ _) = _
    rw [hf,map_mul,col_C,map_pow,recover hn]
  change (border (child a b (r*5) U)).coeff _ = _ at ht
  rw [hc,Polynomial.coeff_C_mul,hu,centered_top he base_away] at ht
  have hh := ((GD.unit_monic hn).pow r).coeff_natDegree
  rw [natDegree_pow,GD.unit_degree hn,hd] at hh
  rw [hh,mul_one,Polynomial.eval_pow,Polynomial.eval_X] at ht
  rw [hc,ht,show (-1:K)^5 = -1 by ring]

open Cluster Opposite
open scoped Classical
variable [CharZero K]

theorem Mothers.away_side (h : Mothers P Q J D c)
    (path : Shifts 2 3 c 5 (center (-1) P) (center (-1) Q) U V)
    (t : Tie U V 2 3 5 a b) (u : Cut 2 3 D c 5 a b d e) (s : Split U V H 2 3 5 a b) :
    Side (child a b 10 U) (-(child a b 15 V)) (GD.unitLeading (col H)) (-(b:K)*J) d e := by
  obtain ⟨_,_,_,_,hp,hq⟩ := s.powers
  have hn := s.col_ne t.bp
  have hd := s.degree t.bp
  have hs : localJac (↑(2*D:ℕ)) (↑(3*D:ℕ)) (center (-1) P) (center (-1) Q) =
      C J*x K^((2+3)*D-c) := by
    rw [center,localJac_subst_y,h.eqn]; simp [y]
  have hh := inward_source t.first t.second (path.keep hs)
  rw [u.external,u.external] at hh
  have he : -((a:ℤ)*(2*5:ℕ)) + -((a:ℤ)*(3*5:ℕ)) + a + b*↑((2+3)*D-c:ℕ) = ↑((2+3)*d-e:ℕ) := by
    have hi := u.diff h.bound
    rw [inward_zero,inward_one] at hi
    rw [Nat.cast_sub u.bound]
    linear_combination -hi
  rw [he,Int.toNat_natCast,Int.cast_natCast] at hh
  refine ⟨u.dp,u.bound,GD.unit_monic hn,(GD.unit_degree hn).trans hd,?_,?_,
    mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr t.bp.ne')) h.jn,?_⟩
  · simpa using normalized t.first t.bp hp hn hd path.border_eq.1 h.first
  · rw [map_neg]
    have h₀ := normalized t.second t.bp hq hn hd path.border_eq.2 h.second
    rw [show (-1:K)^3 = -1 by ring,map_neg,map_one,neg_mul,one_mul] at h₀
    exact neg_eq_iff_eq_neg.mpr h₀
  · have ht := localJac_scale (↑(2*d:ℕ)) (↑(3*d:ℕ)) (child a b (2*5) U) (child a b (3*5) V) 1 (-1)
    simp only [child,hh,map_neg,map_one,neg_mul,one_mul] at ht
    rw [neg_mul,map_neg,neg_mul]
    exact ht

theorem Front.away_side (h : Front P Q f J)
    (path : Shifts 2 3 5 5 (center (-1) P) (center (-1) Q) U V)
    (t : Tie U V 2 3 5 a b) (u : Cut 2 3 10 5 5 a b d e) (s : Split U V H 2 3 5 a b) :
    Side (child a b 10 U) (-(child a b 15 V)) (GD.unitLeading (col H)) (-(b:K)*J) d e :=
  h.mothers.away_side path t u s

omit [CharZero K] in
theorem parent (h : Chart U V 2 3 D c 5) : Parent U 2 D 5 := by
  intro d e _ hd
  have hx := hd 0
  rw [row_order_zero,h.first.ord] at hx
  exact cancel_step (n := 5) (by decide : 0 < 2) hx

omit [CharZero K] in
theorem options {xs : List ℕ}
    (hm : (⟨a,b,d,e,r,xs⟩ : Choice) ∈ live 2 3 10 5 5 0 1 5) :
    (a = 1 ∧ b = 1 ∧ d = 5 ∧ e = 4 ∧ ∀ i ∈ r::xs, i ≤ 3) ∨
    (a = 1 ∧ b = 2 ∧ d = 15 ∧ e = 9 ∧ ∀ i ∈ r::xs, i ≤ 2) ∨
    (a = 7 ∧ b = 4 ∧ d = 5 ∧ e = 13 ∧ ∀ i ∈ r::xs, i ≤ 1) := by
  have hh : (live 2 3 10 5 5 0 1 5).all (fun p =>
    (decide (p.a = 1 ∧ p.b = 1 ∧ p.d = 5 ∧ p.e = 4) && (p.zero::p.orders).all (· ≤ 3)) ||
    (decide (p.a = 1 ∧ p.b = 2 ∧ p.d = 15 ∧ p.e = 9) && (p.zero::p.orders).all (· ≤ 2)) ||
    (decide (p.a = 7 ∧ p.b = 4 ∧ p.d = 5 ∧ p.e = 13) && (p.zero::p.orders).all (· ≤ 1))) = true :=
    by decide +kernel
  simpa only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc,
    or_assoc] using List.all_eq_true.mp hh _ hm

theorem cap {L : Polynomial K} (hn : col H ≠ 0)
    (ho : Orbits (GD.unitLeading (col H)) L b ((col H).rootMultiplicity 0))
    (h₀ : ∀ i ∈ (col H).rootMultiplicity 0::masses L, i ≤ k) (z : K) :
    (GD.unitLeading (col H)).rootMultiplicity z ≤ k := by
  by_cases hz : z = 0
  · rw [hz,GD.unit_order hn]; exact h₀ _ (List.mem_cons_self)
  rw [ho.order hz]
  rcases Nat.eq_zero_or_pos (L.rootMultiplicity (z^b)) with he|hp
  · omega
  exact h₀ _ (List.mem_cons_of_mem _ ((masses_mem L).mpr ⟨_,(GD.root_mem ho.ne).mpr hp,rfl⟩))

theorem Front.away [IsAlgClosed K] (h : Front P Q f J) :
    ∃ U V T g α, Away P Q U V T g α J 1 1 5 4 3 ∨
      Away P Q U V T g α J 1 2 15 9 2 ∨ Away P Q U V T g α J 7 4 5 13 1 := by
  obtain ⟨U,V,a,b,d,e,path,h',t,u,he|⟨hlt,H,s,hm⟩⟩ := h.right.resolve
  · exact absurd (h'.gridEnd t u he (grid_one _) (grid_one _)) (by decide +kernel)
  obtain ⟨L,ho,hL⟩ := Cluster.split h' (parent h') (grid_one _) (grid_one _) t u hlt s hm
  obtain ⟨α,T,ht⟩ := path.carry
  have hv {k : ℕ} (hh : ∀ i ∈ (col H).rootMultiplicity 0::masses L, i ≤ k) :
      Away P Q U V T (GD.unitLeading (col H)) α J a b d e k :=
    ⟨t.ap,t.bp,t.first,t.second,path,ht,h.away_side path t u s,cap (s.col_ne t.bp) ho hh⟩
  refine ⟨U,V,T,GD.unitLeading (col H),α,?_⟩
  rcases options hL with ⟨rfl,rfl,rfl,rfl,hk⟩ | ⟨rfl,rfl,rfl,rfl,hk⟩ | ⟨rfl,rfl,rfl,rfl,hk⟩
  · exact .inl (hv hk)
  · exact .inr (.inl (hv hk))
  · exact .inr (.inr (hv hk))

end J2.Twin
