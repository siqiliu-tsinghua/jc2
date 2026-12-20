module

public import J2.Fourteen392.LocalRows
public import J2.Fourteen392.CheckAmps

/-! # 左右两点的移位系数与线性卷积 -/

@[expose] public section
noncomputable section
namespace J2.Fourteen392.Place
open Polynomial Orbit360 Check.Horner Check.Packed Check.Lanes.Quotient


variable {K R : Type*} [Field K] {x : K} {c : Plan}

section
variable [Add R] [Sub R] [Mul R] [NatCast R] [Pow R ℕ]

def conv (f g : Row R) (n : ℕ) :=
  combine (n+1) (fun i => f i*g (n-i))

def tick (f : Row R) (n : ℕ) := num n*f n

def stroke (f g : Row R) (n : ℕ) :=
  num 3*conv f (fun i =>
    conv f (tick g) i - conv (fun j => num 10*f j + num 3*tick f j) g i) n

def bin (r : R) (j n : ℕ) := r^(j-n) * num (j.choose n)

def shifted (p : Shape R) (r u : R) (n : ℕ) :=
  u*(p.c*bin r 0 n + p.b*bin r 1 n + p.a*bin r 2 n + p.e*bin r 3 n)

def square (r : R) := bin (num 2*r-num 1) 2

def stem (p : Shape R) (r u : R) := conv (square r) (shifted p r u)
def front (p : Shape R) (r u : R) := conv (square r) (stem p r u)

def mon (r μ : R) (j n : ℕ) := if j < 7 then μ*bin r j n else num 0

def wave (p : Shape R) (r u μ : R) (j : ℕ) :=
  stroke (front p r u) (conv (stem p r u) (mon r μ j))

end

variable {v : Row K} {S : K[X]} {p : Shape K} {r u μ d t : K} {M : Row K}

def Blends (v : Row K) (A : Table K) (f : Row K) : Prop :=
  ∀ i, Mix v (fun j => A j i) (f i)

theorem Blends.conv_ok {A : Table K} {f : Row K} (h : Blends v A f) (g : Row K) :
    Blends v (fun j => conv g (A j)) (conv g f) := by
  intro n
  exact mix_combine (f := fun i j => g i*A j (n-i)) (g := fun i => g i*f (n-i))
    (n := n+1) (fun i _ => (h (n-i)).scale _)

theorem Blends.stroke_ok {A : Table K} {f : Row K} (h : Blends v A f) (g : Row K) :
    Blends v (fun j => stroke g (A j)) (stroke g f) := by
  have ht : Blends v (fun j => tick (A j)) (tick f) :=
    fun n => (h n).scale (num n)
  let w := fun j => num 10*g j + num 3*tick g j
  have hh : Blends v (fun j i => conv g (tick (A j)) i - conv w (A j) i)
      (fun i => conv g (tick f) i - conv w f i) :=
    fun i => (ht.conv_ok g i).sub (h.conv_ok w i)
  exact fun n => (hh.conv_ok g n).scale (num 3)

theorem conv_eq (F G : K[X]) : conv F.coeff G.coeff = (F*G).coeff := by
  funext n
  rw [conv,combine_eq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => F.coeff i * G.coeff j)]

theorem tick_eq (F : K[X]) : tick F.coeff = (X*derivative F).coeff := by
  funext n
  cases n with
  | zero => simp [tick,num]
  | succ n => rw [tick,coeff_X_mul,coeff_derivative,mul_comm]; simp [num]

theorem stroke_eq (F G : K[X]) : stroke F.coeff G.coeff = (swing F G).coeff := by
  have hw : (fun j => num 10*F.coeff j + num 3*tick F.coeff j) =
      (10*F+3*(X*derivative F)).coeff := by
    funext j
    rw [tick_eq,coeff_add,coeff_ofNat_mul,coeff_ofNat_mul]
    simp [num]
  have hs : swing F G = 3*(F*(F*(X*derivative G) - (10*F+3*(X*derivative F))*G)) := by
    unfold swing
    ring
  funext n
  rw [stroke,hw,tick_eq,conv_eq,conv_eq,hs,coeff_ofNat_mul]
  simp only [← coeff_sub,conv_eq,num,Nat.cast_ofNat]

theorem square_eq (r : K) : square r = (partner r^2).coeff := by
  funext n
  rw [square,bin,partner,coeff_X_add_C_pow]
  simp [num]

theorem shifted_eq (p : Shape K) (r u : K) :
    shifted p r u = ((C u*p.poly).comp (X+C r)).coeff := by
  have he : (C u*p.poly).comp (X+C r) = C u*(C p.c*(X+C r)^0+C p.b*(X+C r)^1+
      C p.a*(X+C r)^2+C p.e*(X+C r)^3) := by
    simp [Shape.poly,mul_comp,add_comp,pow_comp]
  rw [he]
  funext n
  simp only [shifted,bin,num,coeff_C_mul,coeff_add,coeff_X_add_C_pow]

theorem stem_eq (p : Shape K) (r u : K) :
    stem p r u = (partner r^2*((C u*p.poly).comp (X+C r))).coeff := by
  rw [stem,square_eq,shifted_eq,conv_eq]

theorem front_eq (p : Shape K) (r u : K) :
    front p r u = (headAt (C u*p.poly) r).coeff := by
  rw [front,square_eq,stem_eq,conv_eq,headAt,← mul_assoc,← pow_add]

theorem mon_blend (h : S.natDegree ≤ 6) (r μ d t : K) (M : Row K) :
    Blends (coords S d t M) (mon r μ) ((C μ*S).comp (X+C r)).coeff := by
  intro n
  constructor
  rw [dot,show 14 = 7+7 from rfl,Finset.sum_range_add]
  have hi (j : ℕ) : mon r μ (7+j) n = 0 := by simp [mon,num]
  simp only [hi,zero_mul,Finset.sum_const_zero,add_zero]
  have hs := S.as_sum_range_C_mul_X_pow' (n := 7) (by omega)
  rw [mul_comp,C_comp,coeff_C_mul]
  conv_rhs => rw [hs,sum_comp,finsetSum_coeff,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  simp only [mon,coords,hj',ite_true,bin,num,mul_comp,C_comp,pow_comp,X_comp,coeff_C_mul,
    coeff_X_add_C_pow]
  ring

theorem wave_eq (h : S.natDegree ≤ 6) (p : Shape K) (r u μ d t : K) (M : Row K) :
    Blends (coords S d t M) (wave p r u μ)
      (swing (headAt (C u*p.poly) r) (turnAt (C u*p.poly) (C μ*S) r)).coeff := by
  have he := ((mon_blend h r μ d t M).conv_ok (stem p r u)).stroke_ok (front p r u)
  have hh : stroke (front p r u) (conv (stem p r u) ((C μ*S).comp (X+C r)).coeff) =
      (swing (headAt (C u*p.poly) r) (turnAt (C u*p.poly) (C μ*S) r)).coeff := by
    rw [front_eq,stem_eq,conv_eq,stroke_eq,turnAt]
  rw [hh] at he
  exact he

end J2.Fourteen392.Place
