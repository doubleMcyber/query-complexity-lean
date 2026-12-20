import QueryComplexityLean.Paper4.Counting

/-! A two-round discretisation of the scalar-amplitude transfer equations.
    The three coordinates at a level are incoming, outgoing, and parked. -/
noncomputable section
open PC.Finish Real Matrix Finset
namespace PC.Transfer.Sim
set_option maxHeartbeats 1900000
abbrev V := Fin 3 → ℝ
abbrev Field3 := ℕ → V
def sq (v : V) := ∑ j, (v j)^2
def unit (v : Field3) := ∀ l, sq (v l) = 1
def masses (x : Field3) : State := fun l => sq (x l)
def magnitude (x : Field3) : State := fun l => √(sq (x l))
def embed (v : Field3) (p : State) : Field3 := fun l => p l • v l
def mirror (v x : Field3) : Field3 := fun l => (2 * (v l ⬝ᵥ x l)) • v l - x l
def incoming (t : ℕ → ℝ) (l : ℕ) := if l=0 then 0 else t (l-1)
def spin (t : ℕ → ℝ) (x : Field3) : Field3 := fun l =>
  ![cos (incoming t l)*x l 0 + sin (incoming t l)*x (l-1) 1,
    cos (t l)*x l 1 - sin (t l)*x (l+1) 0, x l 2]
def angles (N b : ℕ) (l : ℕ) := if l < b then beta N b l else 0
def echo (t : ℕ → ℝ) (v x : Field3) := spin t (mirror v (spin t x))
def march (t : ℕ → ℝ) (v : Field3) (p : State) := magnitude (echo t v (embed v p))
def energy (b : ℕ) (p : State) := ∑ i ∈ range (b+1), (p i)^2
def err (b : ℕ) (p q : State) := √(energy b (p-q))

variable {N b : ℕ} {v : Field3}

lemma sq_nn (x : V) : 0 ≤ sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma sq3 (x : V) : sq x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [sq,Fin.sum_univ_succ,add_assoc]
lemma coord_le (x : V) (j : Fin 3) : |x j| ≤ √(sq x) :=
  Real.abs_le_sqrt (single_le_sum (fun k _ => sq_nonneg (x k)) (mem_univ j))
lemma unit_le (hv : unit v) (l j) : |v l j| ≤ 1 := by
  simpa [hv l] using coord_le (v l) j

lemma sq_embed (hv : unit v) (p : State) (l : ℕ) : sq (embed v p l) = p l ^ 2 := by
  simp only [sq,embed,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [show ∑ j, v l j ^ 2 = 1 from hv l,mul_one]

lemma sq_mirror (hv : unit v) (x : Field3) (l : ℕ) :
    sq (mirror v x l) = sq (x l) := by
  have he : ∀ a : ℝ, sq (a • v l - x l) =
      a^2 * sq (v l) - 2*a*(v l ⬝ᵥ x l) + sq (x l) := by
    intro a
    simp only [sq,dotProduct,Finset.mul_sum,← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [mirror, he,hv]
  ring

lemma norm_gap (x y : V) : (√(sq x)-√(sq y))^2 ≤ sq (x-y) := by
  have he : sq (x-y) = sq x + sq y - 2 * ∑ j, x j*y j := by
    simp only [sq,Finset.mul_sum, ← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [Pi.sub_apply]
    ring
  have hc : (∑ j, x j*y j) ≤ √(sq x)*√(sq y) := by
    rw [← Real.sqrt_mul (sq_nn _)]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ x y)
  rw [he]
  nlinarith only [hc,Real.sq_sqrt (sq_nn x), Real.sq_sqrt (sq_nn y)]

def flux (t : ℕ → ℝ) (x : Field3) (l : ℕ) :=
  (cos (t l)*x l 1 - sin (t l)*x (l+1) 0)^2 - x l 1 ^ 2

lemma spin_flux (t : ℕ → ℝ) (x : Field3) (l : ℕ) :
    sq (spin t x l) = sq (x l) + flux t x l - incoming (flux t x) l := by
  rw [sq3,sq3]
  cases l with
  | zero => simp [spin,flux,incoming]; ring
  | succ l =>
    simp [spin,flux,incoming]
    linear_combination (x l 1 ^ 2+x (l+1) 0 ^ 2)*Real.sin_sq_add_cos_sq (t l)

lemma spin_energy (t : ℕ → ℝ) (ht : t b = 0) (x : Field3) :
    ∑ l ∈ range (b+1), sq (spin t x l) = ∑ l ∈ range (b+1), sq (x l) := by
  have e : (∑ l ∈ range (b+1), incoming (flux t x) l) = ∑ l ∈ range (b+1), flux t x l := by
    rw [sum_range_succ',sum_range_succ]
    simp [incoming,flux,ht]
  simp only [spin_flux, sum_sub_distrib, sum_add_distrib, e, add_sub_cancel_right]

lemma spin_sub (t : ℕ → ℝ) (x y : Field3) : spin t x - spin t y = spin t (x-y) := by
  funext l j
  fin_cases j <;> simp [spin] <;> ring
lemma mirror_sub (v x y : Field3) : mirror v x - mirror v y = mirror v (x-y) := by
  funext l j
  simp only [mirror, Pi.sub_apply,Pi.smul_apply,smul_eq_mul,dotProduct_sub]
  ring

lemma echo_energy (t : ℕ → ℝ) (ht : t b = 0) (hv : unit v) (x : Field3) :
    ∑ l ∈ range (b+1), sq (echo t v x l) = ∑ l ∈ range (b+1), sq (x l) := by
  unfold echo
  rw [spin_energy t ht]
  simp only [sq_mirror hv]
  exact spin_energy t ht x

lemma contract (t : ℕ → ℝ) (ht : t b = 0) (hv : unit v) (p q : State) :
    err b (march t v p) (march t v q) ≤ err b p q := by
  have hs : echo t v (embed v p) - echo t v (embed v q) = echo t v (embed v (p-q)) := by
    have he : embed v p - embed v q = embed v (p-q) := by
      funext l
      exact (sub_smul _ _ _).symm
    rw [echo,echo,spin_sub,mirror_sub,spin_sub,he]
    rfl
  unfold err energy
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ l ∈ range (b+1), sq ((echo t v (embed v p)-echo t v (embed v q)) l) :=
      sum_le_sum fun _ _ => norm_gap _ _
    _ = _ := by rw [hs, echo_energy t ht hv]; simp only [sq_embed hv]

lemma energy_nn (b : ℕ) (p : State) : 0 ≤ energy b p := sum_nonneg fun _ _ => sq_nonneg _
lemma err_coord {i : ℕ} (hi : i ≤ b) (p q : State) : |p i - q i| ≤ err b p q :=
  Real.abs_le_sqrt (single_le_sum (f:=fun l => ((p-q) l)^2)
    (fun _ _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi)))

lemma err_triangle (b : ℕ) (p q r : State) : err b p r ≤ err b p q + err b q r := by
  let x := p-q
  let y := q-r
  have he : energy b (p-r) = energy b x + energy b y +
      2 * ∑ j ∈ range (b+1), x j*y j := by
    simp only [energy, Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simp only [x,y,Pi.sub_apply]
    ring
  have hc : (∑ j ∈ range (b+1), x j*y j) ≤ √(energy b x)*√(energy b y) := by
    rw [← Real.sqrt_mul (energy_nn _ _)]
    exact Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq _ x y)
  change √(energy b (p-r)) ≤ √(energy b x)+√(energy b y)
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity,by nlinarith only [he,hc,Real.sq_sqrt (energy_nn b x),Real.sq_sqrt (energy_nn b y)]⟩

def rank (x : Field3) (i : ℕ) : PC.Two :=
  let u : Bit → ℝ := ![x i 1,x (i+1) 0]
  vecMulVec u (star u)

lemma load_eq (M : ℕ → PC.Two) (l : ℕ) : loadB b M l =
    (if l<b then M l 0 0 else 0) +
      (if 0<l ∧ l≤b then M (l-1) 1 1 else 0) := by
  unfold loadB
  rw [sum_comm,Fin.sum_univ_two]
  cases l with
  | zero => simp
  | succ l => simp

lemma edge_rot (x : Field3) (i : ℕ) (hi : i < b) :
    singleEvolve N b i (rank x i) = rank (spin (angles N b) x) i := by
  ext u v
  fin_cases u <;> fin_cases v <;>
    simp [singleEvolve,rank,vecMulVec,spin,angles,rot,incoming,hi,
      Matrix.mul_apply,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring

lemma spin_step (N b : ℕ) (x : Field3) :
    Step N b (masses x) (masses (spin (angles N b) x)) := by
  let y := spin (angles N b) x
  have e (l : ℕ) : loadB b (fun i => singleEvolve N b i (rank x i)) l = loadB b (rank y) l := by
    apply sum_congr rfl
    intro i hi
    simp only [y,edge_rot (N:=N) x i (mem_range.mp hi)]
  have f (z : Field3) (l : ℕ) : loadB b (rank z) l =
      (if l<b then z l 1 ^ 2 else 0)+(if 0<l ∧ l≤b then z l 0 ^ 2 else 0) := by
    rw [load_eq]
    cases l <;> simp [rank,vecMulVec,pow_two]
  refine ⟨rank x,fun i _ => posSemidef_vecMulVec_self_star _,?_,?_⟩
  · intro l
    rw [f,masses,sq3]
    split_ifs <;> nlinarith [sq_nonneg (x l 0),sq_nonneg (x l 1),sq_nonneg (x l 2)]
  · intro l
    rw [e,f,f]
    change sq (y l) = sq (x l) - _ + _
    rw [sq3,sq3]
    have h0 : ¬(0<l ∧ l≤b) → y l 0 = x l 0 := by
      intro h
      cases l with
      | zero => simp [y,spin,incoming]
      | succ l => simp [y,spin,incoming,angles,show ¬l<b by omega]
    have h1 : ¬l<b → y l 1 = x l 1 := fun h => by simp [y,spin,angles,h]
    have h2 : y l 2 = x l 2 := rfl
    rw [h2]
    by_cases h : l < b
    · by_cases h' : 0<l ∧ l≤b
      · simp only [h,h',and_self,↓reduceIte]; ring
      · simp only [h,h',↓reduceIte,h0 h']; ring
    · by_cases h' : 0<l ∧ l≤b
      · simp only [h,h',and_self,↓reduceIte,h1 h]; ring
      · simp only [h,h',↓reduceIte,h0 h',h1 h]; ring

lemma physical (N b : ℕ) (hv : unit v) (p : State) :
    ∃ q, Step N b (fun l => p l ^ 2) q ∧
      Step N b q (fun l => (march (angles N b) v p l)^2) := by
  let x := embed v p
  let y := spin (angles N b) x
  have a : masses x = fun l => p l ^ 2 := funext (sq_embed hv p)
  have d : masses (mirror v y) = masses y := funext (sq_mirror hv y)
  have e : (fun l => (march (angles N b) v p l)^2) = masses (spin (angles N b) (mirror v y)) :=
    funext fun l => Real.sq_sqrt (sq_nn _)
  rw [← a,e]
  exact ⟨masses y,spin_step N b x,by rw [← d]; exact spin_step N b _⟩
end PC.Transfer.Sim
end
noncomputable section
open PC.Finish Real Matrix Finset
namespace PC.Transfer.Sim
set_option maxHeartbeats 3000000

def speed (b i : ℕ) := if i < b then 2*√((b:ℝ)-i) else 0
def dt (N : ℕ) := (√(N:ℝ))⁻¹
def bound (b : ℕ) : ℝ := 8*((b:ℝ)+1)

variable {N b i : ℕ} {h K : ℝ} {v : Field3}

lemma bound_ge (b : ℕ) : 1 ≤ bound b := by unfold bound; linarith [Nat.cast_nonneg (α:=ℝ) b]
lemma speed_le (b i : ℕ) : |speed b i| ≤ bound b := by
  have hb := bound_ge b
  unfold speed
  split
  · next hi =>
    have h : (i:ℝ) < b := by exact_mod_cast hi
    rw [abs_of_nonneg (by positivity)]
    unfold bound
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr h.le), Nat.cast_nonneg (α:=ℝ) i,
      sq_nonneg (√((b:ℝ)-i) - 1)]
  · rw [abs_zero]; linarith

lemma dt_info (hN : 1 ≤ N) :
    0 < dt N ∧ dt N ≤ 1 ∧ dt N * √(N:ℝ) = 1 ∧ dt N ^ 2 * N = 1 := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  have ht : 1 ≤ √(N:ℝ) := by simpa using Real.sqrt_le_sqrt h
  have hp : 0 < √(N:ℝ) := by linarith
  unfold dt
  exact ⟨inv_pos.mpr hp, inv_le_one_of_one_le₀ ht,inv_mul_cancel₀ hp.ne',
    by rw [inv_pow,Real.sq_sqrt (by linarith),inv_mul_cancel₀ (by linarith)]⟩

/-- Uniform first-order expansion, also on the two inactive boundary ports. -/
theorem trig (hN : 4*b+2 ≤ N) (i : ℕ) :
    |cos (angles N b i)-1| ≤ bound b*(dt N)^2 ∧
    |sin (angles N b i) - dt N*speed b i| ≤ bound b*(dt N)^2 := by
  have hb := bound_ge b
  have hk : 0 ≤ bound b * dt N ^2 := mul_nonneg (by linarith) (sq_nonneg _)
  by_cases hi : i < b
  case neg => simpa [angles,speed,hi] using hk
  have hn : 4*(b:ℝ)+2 ≤ N := by exact_mod_cast hN
  have hi' : (i:ℝ) < b := by exact_mod_cast hi
  have hin : (0:ℝ) ≤ i := by positivity
  have hn' : 0 < (N:ℝ)-2*i := by linarith
  obtain ⟨hp,_,_,he⟩ := dt_info (N:=N) (by omega)
  let m := ((b:ℝ)-i)/((N:ℝ)-2*i)
  have hm : 0 < m := div_pos (by linarith) hn'
  have hm1 : m ≤ 1 := (div_le_one hn').mpr (by linarith)
  have hem : m*((N:ℝ)-2*i) = (b:ℝ)-i := div_mul_cancel₀ _ hn'.ne'
  have hm2 : m ≤ 2*b*dt N^2 := by
    apply le_of_mul_le_mul_right _ hn'
    have hsub : (N:ℝ) ≤ 2*((N:ℝ)-2*i) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hsub (show 0 ≤ (b:ℝ)*dt N^2 by positivity)
    nlinarith only [hmul,hem,hin,congrArg (fun x => (b:ℝ)*x) he]
  have hcos : cos (angles N b i) = 1 - 2*m := by
    simp only [angles,hi,↓reduceIte,beta,Real.cos_two_mul_eq_one_sub]
    change 1-2*sin (arcsin (√m)) ^ 2 = 1-2*m
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg m])
      (by simpa using Real.sqrt_le_sqrt hm1),Real.sq_sqrt hm.le]
  refine ⟨by rw [hcos,abs_le]; unfold bound; constructor <;> nlinarith [sq_nonneg (dt N)], ?_⟩
  have hsin : 0 ≤ sin (angles N b i) := by
    simp only [angles,hi,↓reduceIte]
    obtain ⟨ht,ht',_⟩ := beta_bounds (N:=N) (b:=b) (by omega) hi
    exact Real.sin_nonneg_of_nonneg_of_le_pi ht.le (by linarith [Real.pi_pos])
  have hw : 0 ≤ speed b i := by simp [speed,hi]
  have hsq : speed b i ^ 2 = 4*((b:ℝ)-i) := by
    simp only [speed,hi,↓reduceIte,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hi'.le)]; ring
  have hex : sin (angles N b i)^2 - (dt N*speed b i)^2 =
      8*i*dt N^2*m - 4*m^2 := by
    have h := Real.sin_sq_add_cos_sq (angles N b i)
    rw [hcos] at h
    rw [mul_pow,hsq]
    nlinarith only [h,congrArg (fun x => x * dt N^2) hem,congrArg (fun x => m*x) he]
  have ha : 0 ≤ 8*i*dt N^2*m := by positivity
  have ha' : 8*i*dt N^2*m ≤ 16*((b:ℝ)*dt N^2)^2 := by
    calc
      _ ≤ 8*b*dt N^2*(2*b*dt N^2) := by gcongr
      _ = _ := by ring
  have hm' : m^2 ≤ (2*b*dt N^2)^2 := by gcongr
  have hbig : 16*((b:ℝ)*dt N^2)^2 ≤ (bound b * dt N^2)^2 := by
    rw [show (16:ℝ) = 4^2 by norm_num,← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    unfold bound
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (sq_nonneg (dt N)),sq_nonneg (dt N)]
  have hsmall : |sin (angles N b i)^2-(dt N*speed b i)^2| ≤ (bound b*dt N^2)^2 := by
    rw [hex,abs_le]
    constructor <;> nlinarith only [ha,ha',hm',hbig,sq_nonneg m]
  have hdiff : (sin (angles N b i)-dt N*speed b i)^2 ≤ (bound b*dt N^2)^2 := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp hsmall
    have hh := mul_nonneg hp.le hw
    rcases le_total (sin (angles N b i)) (dt N*speed b i) with h|h <;> nlinarith
  exact (Real.abs_le_sqrt hdiff).trans_eq (Real.sqrt_sq hk)

def Approx (K h t w : ℝ) :=
  |w| ≤ K ∧ |cos t-1| ≤ K*h^2 ∧ |sin t-h*w| ≤ K*h^2

lemma approx_bounds (hN : 4*b+2 ≤ N) (l : ℕ) :
    Approx (bound b) (dt N) (angles N b l) (speed b l) ∧
    Approx (bound b) (dt N) (incoming (angles N b) l) (incoming (speed b) l) := by
  have ha (j : ℕ) : Approx (bound b) (dt N) (angles N b j) (speed b j) :=
    ⟨speed_le b j,trig hN j⟩
  refine ⟨ha l,?_⟩
  by_cases hl : l=0
  · have hk : 0 ≤ bound b := by linarith [bound_ge b]
    simp [incoming,hl,Approx,hk,mul_nonneg hk (sq_nonneg (dt N))]
  · simpa only [incoming,hl,↓reduceIte] using ha (l-1)

lemma abs_add {a b c d : ℝ} (h : |a| ≤ c) (g : |b| ≤ d) : |a+b| ≤ c+d :=
  (abs_add_le _ _).trans (add_le_add h g)
lemma abs_prod {a b c d : ℝ} (h : |a| ≤ c) (g : |b| ≤ d) : |a*b| ≤ c*d := by
  rw [abs_mul]
  exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)
lemma abs_scale {a b c : ℝ} (h : |a| ≤ c) (g : |b| ≤ 1) : |a*b| ≤ c := by
  simpa using abs_prod h g

lemma Approx.move {t w a b d : ℝ} (hK : 0 ≤ K) (hh : 0 ≤ h) (hh' : h ≤ 1)
    (ht : Approx K h t w) (ha : |a| ≤ d) (hb : |b| ≤ d) :
    |cos t*a + sin t*b - a| ≤ 3*K*h*d := by
  have hd := (abs_nonneg _).trans ha
  have hl : K*h^2 ≤ K*h := mul_le_mul_of_nonneg_left (by nlinarith) hK
  have hs : |sin t| ≤ 2*K*h := by
    have hp : |h*w| ≤ h*K := abs_prod (le_of_eq (abs_of_nonneg hh)) ht.1
    have hf := abs_add ht.2.2 hp
    rw [sub_add_cancel] at hf
    linarith
  rw [show cos t*a + sin t*b - a = (cos t-1)*a + sin t*b by ring]
  exact (abs_add (abs_prod (ht.2.1.trans hl) ha) (abs_prod hs hb)).trans_eq (by ring)

lemma Approx.linear {t w a b : ℝ} (ht : Approx K h t w) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |(cos t*a + sin t*b - a) - h*w*b| ≤ 2*K*h^2 := by
  rw [show (cos t*a+sin t*b-a)-h*w*b = (cos t-1)*a+(sin t-h*w)*b by ring]
  exact (abs_add (abs_scale ht.2.1 ha) (abs_scale ht.2.2 hb)).trans_eq (by ring)

def Tiny (x : Field3) (d : ℝ) := ∀ l j, |x l j| ≤ d
lemma tiny_embed (hv : unit v) {p : State} (hp : ∀ l, |p l| ≤ 1) :
    Tiny (embed v p) 1 := fun l j => abs_scale (hp l) (unit_le hv l j)

lemma spin_move (hN : 4*b+2 ≤ N) {x : Field3} {d : ℝ} (hx : Tiny x d) :
    Tiny (spin (angles N b) x - x) (3*bound b*dt N*d) := by
  have hk : 0 ≤ bound b := by linarith [bound_ge b]
  obtain ⟨hh,hh',_⟩ := dt_info (N:=N) (by omega)
  intro l j
  obtain ⟨hu,hv⟩ := approx_bounds hN l
  fin_cases j
  · exact hv.move hk hh.le hh' (hx l 0) (hx (l-1) 1)
  · simpa [spin, sub_eq_add_neg] using hu.move hk hh.le hh' (hx l 1)
      (show |-(x (l+1) 0)| ≤ d by simpa using hx (l+1) 0)
  · change |x l 2 - x l 2| ≤ _
    have hd := (abs_nonneg _).trans (hx l 2)
    rw [sub_self,abs_zero]
    positivity

lemma tiny_dot (hv : unit v) {x : Field3} {d : ℝ} (hx : Tiny x d) (l : ℕ) :
    |v l ⬝ᵥ x l| ≤ 3*d := by
  calc
    _ ≤ ∑ j, |v l j * x l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, d := sum_le_sum fun j _ => by
      rw [mul_comm]; exact abs_scale (hx l j) (unit_le hv l j)
    _ = _ := by simp

lemma tiny_mirror (hv : unit v) {x : Field3} {d : ℝ} (hx : Tiny x d) :
    Tiny (mirror v x) (7*d) := by
  intro l j
  have ht := abs_scale (abs_prod (show |(2:ℝ)| ≤ 2 by norm_num) (tiny_dot hv hx l)) (unit_le hv l j)
  simp only [mirror,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [sub_eq_add_neg]
  exact (abs_add ht (by simpa using hx l j : |-(x l j)| ≤ d)).trans_eq (by ring)
end PC.Transfer.Sim
end
noncomputable section
open Real Matrix Finset PC.Finish
namespace PC.Transfer.Sim
set_option maxHeartbeats 2200000

def drift (b : ℕ) (v : Field3) (p : State) (l : ℕ) :=
  incoming (speed b) l * v l 0 * v (l-1) 1 * p (l-1) -
    speed b l * v l 1 * v (l+1) 0 * p (l+1)

variable {N b : ℕ} {v : Field3} {p q : State}
lemma projected (hN : 4*b+2 ≤ N) (hv : unit v) (hp : ∀ l, |p l| ≤ 1) (l : ℕ) :
    let x := embed v p
    let d := spin (angles N b) x - x
    |v l ⬝ᵥ d l - dt N*drift b v p l| ≤ 4*bound b*dt N^2 := by
  intro x d
  have hx := tiny_embed hv hp
  obtain ⟨hu,hl⟩ := approx_bounds hN l
  have f : |d l 0-dt N*incoming (speed b) l*x (l-1) 1| ≤ 2*bound b*dt N^2 :=
    hl.linear (hx l 0) (hx (l-1) 1)
  have g : |d l 1-dt N*speed b l*(-x (l+1) 0)| ≤ 2*bound b*dt N^2 := by
    simpa [d,x,spin,sub_eq_add_neg] using hu.linear (hx l 1)
      (show |-(x (l+1) 0)| ≤ 1 by simpa using hx (l+1) 0)
  have dz : d l 2 = 0 := sub_self (x l 2)
  have e : v l ⬝ᵥ d l - dt N*drift b v p l =
      (d l 0-dt N*incoming (speed b) l*x (l-1) 1)*v l 0 +
      (d l 1-dt N*speed b l*(-x (l+1) 0))*v l 1 := by
    simp only [dotProduct,Fin.sum_univ_succ,drift,x,embed,Pi.smul_apply,smul_eq_mul]
    simp [dz]
    ring
  rw [e]
  exact (abs_add (abs_scale f (unit_le hv _ _)) (abs_scale g (unit_le hv _ _))).trans_eq (by ring)

lemma mirror_embed (hv : unit v) (p : State) : mirror v (embed v p) = embed v p := by
  funext l
  have h : v l ⬝ᵥ v l = 1 := by simpa [sq,dotProduct,pow_two] using hv l
  simp only [mirror,embed,dotProduct_smul,h,smul_eq_mul,mul_one]
  module

/-- First-order transverse terms cancel when a reflection is inserted
    between the two physical rounds. No lower bound on any amplitude. -/
lemma echo_identity (t : ℕ → ℝ) (hv : unit v) (p : State) :
    let x := embed v p
    let d := spin t x-x
    echo t v x - embed v (fun l => p l + 2*(v l ⬝ᵥ d l)) =
      spin t (mirror v d)-mirror v d := by
  intro x d
  have e : mirror v (spin t x)-x = mirror v d := by
    simpa only [x,mirror_embed hv] using mirror_sub v (spin t (embed v p)) (embed v p)
  have f : echo t v x - spin t x = spin t (mirror v d) := by
    rw [echo,spin_sub,e]
  have g : embed v (fun l => p l+2*(v l ⬝ᵥ d l)) = x + (mirror v d + d) := by
    funext l
    simp only [x,embed,Pi.add_apply,mirror,sub_add_cancel,add_smul]
  rw [g, ← f]
  unfold d
  abel

def errK (b : ℕ) (A : ℝ) := 63*bound b^2 + 8*bound b + A
def localK (b : ℕ) (A : ℝ) := √(((b:ℝ)+1)*3)*errK b A

lemma localK_pos (b : ℕ) {A : ℝ} (ha : 0 ≤ A) : 0 < localK b A := by
  have hk : 0 < bound b := by linarith [bound_ge b]
  unfold localK errK
  positivity

theorem local_estimate (hN : 4*b+2 ≤ N) (hv : unit v) (hp : ∀ l, |p l| ≤ 1) (hq : 0 ≤ q)
    {A : ℝ} (ha : 0 ≤ A)
    (he : ∀ l ≤ b, |p l + 2*dt N*drift b v p l - q l| ≤ A*dt N^2) :
    err b (march (angles N b) v p) q ≤ localK b A * dt N^2 := by
  let x := embed v p
  let t := angles N b
  let d := spin t x-x
  let w : State := fun l => p l + 2*(v l ⬝ᵥ d l)
  let M := errK b A * dt N^2
  have hK : 0 < bound b := by linarith [bound_ge b]
  have hm : 0 ≤ M := by unfold M errK; positivity
  have hg : Tiny (echo t v x-embed v w) (63*(bound b)^2 * dt N^2) := by
    have h := spin_move hN (tiny_mirror hv (spin_move hN (tiny_embed hv hp)))
    rw [show echo t v x-embed v w = spin t (mirror v d)-mirror v d from echo_identity t hv p]
    convert h using 1
    ring
  have hpt (l : ℕ) (hl : l ≤ b) : |w l - q l| ≤ (8*bound b+A)*dt N^2 := by
    have f : |v l ⬝ᵥ d l - dt N*drift b v p l| ≤ 4*bound b*dt N^2 := projected hN hv hp l
    have g := abs_add (abs_prod (show |(2:ℝ)| ≤ 2 by norm_num) f) (he l hl)
    unfold w
    convert g using 1 <;> ring
  have small (l : ℕ) (hl : l ≤ b) (j : Fin 3) :
      |(echo t v x l-embed v q l) j| ≤ M := by
    have e : (echo t v x l-embed v q l) j =
        (echo t v x-embed v w) l j + (w l-q l)*v l j := by
      simp only [embed,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring
    rw [e]
    exact (abs_add (hg l j) (abs_scale (hpt l hl) (unit_le hv l j))).trans_eq
      (by unfold M errK; ring)
  have hc (l : ℕ) (hl : l ≤ b) : (march t v p l - q l)^2 ≤ 3*M^2 := by
    have h := norm_gap (echo t v x l) (embed v q l)
    rw [sq_embed hv,Real.sqrt_sq (hq l)] at h
    refine h.trans ?_
    calc
      _ ≤ ∑ _j : Fin 3, M^2 := by
        apply sum_le_sum
        intro j _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (small l hl j) _
      _ = _ := by simp
  rw [err, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (localK_pos b ha).le (sq_nonneg _),?_⟩
  calc
    _ ≤ ∑ _l ∈ range (b+1), 3*M^2 := sum_le_sum fun l hl => hc l (Nat.le_of_lt_succ (mem_range.mp hl))
    _ = _ := by
      simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,localK,M]
      simp only [mul_pow,Real.sq_sqrt (show 0 ≤ ((b:ℝ)+1)*3 by positivity)]
      ring

end PC.Transfer.Sim
end
noncomputable section
open Real MeasureTheory Set PC.Finish
open scoped Interval
namespace PC.Transfer.Sim
set_option maxHeartbeats 2400000

variable {a t u T : ℝ} {b : ℕ}

def avg (a t : ℝ) (f g : ℝ → ℝ) := (∫ r in a..t, f r*g r)/(t-a)

lemma avg_nonneg (hat : a < t) (f : ℝ → ℝ) : 0 ≤ avg a t f f :=
  div_nonneg (intervalIntegral.integral_nonneg hat.le (fun _ _ => mul_self_nonneg _))
    (sub_nonneg.mpr hat.le)

lemma avg_mul (hat : a < t) (f g : ℝ → ℝ) : avg a t f g * (t-a) =
    ∫ r in a..t, f r*g r := div_mul_cancel₀ _ (sub_pos.mpr hat).ne'

/-- A product control is averaged without violating either endpoint budget. -/
lemma average_factor (hat : a < t) (f g : ℝ → ℝ)
    (hff : IntervalIntegrable (fun r => f r*f r) volume a t)
    (hgg : IntervalIntegrable (fun r => g r*g r) volume a t)
    (hfg : IntervalIntegrable (fun r => f r*g r) volume a t) :
    ∃ z : ℝ, z*√(avg a t g g) = avg a t f g ∧ z^2 ≤ avg a t f f := by
  let A := avg a t f f
  let B := avg a t g g
  let C := avg a t f g
  have ha := avg_nonneg hat f
  have hb := avg_nonneg hat g
  have e (s : ℝ) : 2*s*C ≤ A + s^2*B := by
    have h : (∫ r in a..t, 2*s*(f r*g r)) ≤ ∫ r in a..t, f r*f r + s^2*(g r*g r) := by
      apply intervalIntegral.integral_mono_on hat.le (hfg.const_mul _) (hff.add (hgg.const_mul _))
      intro r _
      nlinarith only [sq_nonneg (f r-s*g r)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hff (hgg.const_mul _),
      intervalIntegral.integral_const_mul,← avg_mul hat, ← avg_mul hat, ← avg_mul hat] at h
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hat)
    unfold A B C
    linarith
  by_cases hz : B = 0
  · have hc : C = 0 := by
      by_contra hc
      have he := e ((A+1)/(2*C))
      rw [hz,mul_zero,add_zero] at he
      have h' : 2*((A+1)/(2*C))*C = A+1 := by field_simp
      linarith
    exact ⟨0,by rw [zero_mul]; exact hc.symm,by simpa using ha⟩
  · have hp : 0 < B := lt_of_le_of_ne hb (Ne.symm hz)
    have h := e (C/B)
    field_simp at h
    refine ⟨C/√B,div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne',?_⟩
    rw [div_pow,Real.sq_sqrt hp.le,div_le_iff₀ hp]
    change C^2 ≤ A*B
    nlinarith

/-- Paper's amplitude ODE. Inputs c,s are incoming and outgoing shares.
    We require absolute continuity of amplitudes and local integrability
    of the products of shares. Piecewise continuous shares suffice. -/
structure Schedule (b : ℕ) (T : ℝ) where
  x : ℝ → State
  c : ℕ → ℝ → ℝ
  s : ℕ → ℝ → ℝ
  start : ∀ i, x 0 i = if i=0 then 1 else 0
  rangeX : ∀ t ∈ Icc 0 T, ∀ i, x t i ∈ Icc (0:ℝ) 1
  budget : ∀ t ∈ Icc 0 T, ∀ i, c i t ^2 + s i t ^2 ≤ 1
  reg : ∀ i, AbsolutelyContinuousOnInterval (fun t => x t i) 0 T
  integrable : ∀ a t, 0 ≤ a → a ≤ t → t ≤ T → ∀ i,
    IntervalIntegrable (fun r => c i r*c i r) volume a t ∧
    IntervalIntegrable (fun r => s i r*s i r) volume a t ∧
    IntervalIntegrable (fun r => s i r*c (i+1) r) volume a t
  ode : ∀ i, ∀ᵐ r ∂volume, r ∈ Icc 0 T →
    deriv (fun t => x t i) r =
      incoming (speed b) i * (s (i-1) r * c i r) * x r (i-1) -
      speed b i * (s i r * c (i+1) r) * x r (i+1)

namespace Schedule
variable (S : Schedule b T)
lemma x_le (ht : t ∈ Icc 0 T) (l : ℕ) : |S.x t l| ≤ 1 :=
  by rw [abs_of_nonneg (S.rangeX t ht l).1]; exact (S.rangeX t ht l).2

lemma coupling (ht : t ∈ Icc 0 T) (l m : ℕ) : |S.s l t*S.c m t| ≤ 1 := by
  have hs : |S.s l t| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [S.budget t ht l,sq_nonneg (S.c l t)]
  have hc : |S.c m t| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [S.budget t ht m,sq_nonneg (S.s m t)]
  exact abs_scale hs hc

lemma in_le (b l : ℕ) : |incoming (speed b) l| ≤ bound b := by
  cases l
  · simp [incoming]; linarith [bound_ge b]
  · simpa [incoming] using speed_le b _

def frozen (a : ℝ) (l : ℕ) (r : ℝ) :=
  incoming (speed b) l * (S.s (l-1) r*S.c l r) * S.x a (l-1) -
  speed b l * (S.s l r*S.c (l+1) r) * S.x a (l+1)

lemma velocity_bound (hr : u ∈ Icc 0 T) (l : ℕ) :
    |S.frozen u l u| ≤ 2*bound b := by
  apply (abs_sub _ _).trans
  exact (add_le_add (abs_scale (abs_scale (in_le b l) (S.coupling hr _ _)) (S.x_le hr _))
    (abs_scale (abs_scale (speed_le b l) (S.coupling hr _ _)) (S.x_le hr _))).trans_eq (by ring)

lemma ac_on (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (l : ℕ) :
    AbsolutelyContinuousOnInterval (fun r => S.x r l) a t := by
  apply (S.reg l).mono
  rw [uIcc_of_le hat, uIcc_of_le (ha.trans (hat.trans ht))]
  exact Icc_subset_Icc ha ht

lemma lip (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ T) (l : ℕ) :
    |S.x t l-S.x a l| ≤ 2*bound b*(t-a) := by
  rw [← (S.ac_on ha hat ht l).integral_deriv_eq_sub, ← Real.norm_eq_abs,
    ← abs_of_nonneg (sub_nonneg.mpr hat)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [S.ode l] with r hr h
  rw [uIoc_of_le hat] at h
  have h' : r ∈ Icc 0 T := ⟨ha.trans h.1.le,h.2.trans ht⟩
  rw [Real.norm_eq_abs,hr h']
  exact S.velocity_bound h' l

lemma averaged (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ T) :
    ∃ v : Field3, unit v ∧ ∀ l, v l 1 * v (l+1) 0 = avg a t (S.s l) (S.c (l+1)) := by
  have hi := S.integrable a t ha hat.le ht
  have e (l : ℕ) := average_factor hat (S.s l) (S.c (l+1)) (hi l).2.1 (hi (l+1)).1 (hi l).2.2
  choose z h using e
  let w := fun l => √(avg a t (S.c l) (S.c l))
  have hbudget (l) : w l ^2 + z l ^2 ≤ 1 := by
    have hg : (∫ r in a..t, S.c l r*S.c l r + S.s l r*S.s l r) ≤ ∫ _r in a..t, (1:ℝ) := by
      apply intervalIntegral.integral_mono_on hat.le ((hi l).1.add (hi l).2.1) intervalIntegrable_const
      intro r hr
      simpa only [pow_two] using S.budget r ⟨ha.trans hr.1,hr.2.trans ht⟩ l
    rw [intervalIntegral.integral_add (hi l).1 (hi l).2.1,intervalIntegral.integral_const,
      smul_eq_mul,mul_one] at hg
    unfold w
    rw [Real.sq_sqrt (avg_nonneg hat _)]
    refine (add_le_add le_rfl (h l).2).trans ?_
    unfold avg
    rw [← add_div]
    exact (div_le_one (sub_pos.mpr hat)).mpr hg
  let v : Field3 := fun l => ![w l,z l,√(1-(w l ^2+z l ^2))]
  refine ⟨v,?_,fun l => (h l).1⟩
  intro l
  rw [sq3]
  simp [v,Real.sq_sqrt (sub_nonneg.mpr (hbudget l))]

lemma frozen_delta (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ T) (l : ℕ) :
    |S.x t l-S.x a l - ∫ r in a..t, S.frozen a l r| ≤
      4*bound b^2*(t-a)^2 := by
  have hreg := S.ac_on ha hat.le ht l
  have hi := S.integrable a t ha hat.le ht
  have hleft : IntervalIntegrable (fun r => incoming (speed b) l * (S.s (l-1) r*S.c l r) *
      S.x a (l-1)) volume a t := by
    cases l with
    | zero => simp [incoming]
    | succ m => exact ((hi m).2.2.const_mul _).mul_const _
  have hf : IntervalIntegrable (S.frozen a l) volume a t :=
    hleft.sub (((hi l).2.2.const_mul _).mul_const _)
  have hk : 0 ≤ bound b := by linarith [bound_ge b]
  rw [← hreg.integral_deriv_eq_sub, ← intervalIntegral.integral_sub hreg.intervalIntegrable_deriv hf,
    ← Real.norm_eq_abs]
  have hex : 4*bound b^2*(t-a)^2 = 4*bound b^2*(t-a)*|t-a| := by
    rw [abs_of_pos (sub_pos.mpr hat)]; ring
  rw [hex]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [S.ode l] with r hr h
  rw [uIoc_of_le hat.le] at h
  have h' : r ∈ Icc 0 T := ⟨ha.trans h.1.le,h.2.trans ht⟩
  have hx (j : ℕ) : |S.x r j-S.x a j| ≤ 2*bound b*(t-a) :=
    (S.lip ha h.1.le h'.2 j).trans (by gcongr; exact h.2)
  have f := abs_prod (abs_scale (in_le b l) (S.coupling h' (l-1) l)) (hx (l-1))
  have g := abs_prod (abs_scale (speed_le b l) (S.coupling h' l (l+1))) (hx (l+1))
  rw [hr h',Real.norm_eq_abs,frozen]
  convert (abs_sub _ _).trans (add_le_add f g) using 1
  · congr 1
    ring
  · ring

lemma mean_drift (ha : 0 ≤ a) (hat : a < t) (ht : t ≤ T)
    {v : Field3} (hv : ∀ l, v l 1 * v (l+1) 0 = avg a t (S.s l) (S.c (l+1))) (l : ℕ) :
    (∫ r in a..t, S.frozen a l r) = (t-a)*drift b v (S.x a) l := by
  have hi := S.integrable a t ha hat.le ht
  have hleft : IntervalIntegrable (fun r => incoming (speed b) l * (S.s (l-1) r*S.c l r) *
      S.x a (l-1)) volume a t := by
    cases l with
    | zero => simp [incoming]
    | succ m => exact ((hi m).2.2.const_mul _).mul_const _
  unfold frozen drift
  rw [intervalIntegral.integral_sub hleft (((hi l).2.2.const_mul _).mul_const _),
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,← avg_mul hat,
    ← avg_mul hat,← hv]
  cases l with
  | zero => simp [incoming]; ring
  | succ l =>
    rw [Nat.succ_sub_one,← hv]
    ring

end Schedule
end PC.Transfer.Sim
end

noncomputable section
open PC.Finish Real Finset Filter
open scoped Topology
namespace PC.Transfer.Sim
set_option maxHeartbeats 2400000

def E (b : ℕ) := localK b (16*bound b^2)
lemma Epos (b : ℕ) : 0 < E b := localK_pos b (by positivity)

variable {a b L N : ℕ} {T : ℝ}
namespace Schedule
variable (S : Schedule b T)

/-- The local defect bound is uniform, including at zero coordinates. -/
theorem one_tick (hN : 4*b+2 ≤ N) (u : ℝ) (hu : 0 ≤ u) (ht : u+2*dt N ≤ T) :
    ∃ v : Field3, unit v ∧
      err b (march (angles N b) v (S.x u)) (S.x (u+2*dt N)) ≤ E b*dt N^2 := by
  have hh := (dt_info (N:=N) (by omega)).1
  have hut : u < u+2*dt N := by linarith
  obtain ⟨v,hv,hc⟩ := S.averaged hu hut ht
  have h₀ : u ∈ Set.Icc 0 T := ⟨hu,hut.le.trans ht⟩
  have h₁ : u+2*dt N ∈ Set.Icc 0 T := ⟨hu.trans hut.le,ht⟩
  refine ⟨v,hv,local_estimate hN hv (S.x_le h₀) (fun l => (S.rangeX _ h₁ l).1)
    (A:=16*bound b^2) (by positivity) ?_⟩
  intro l _
  have e := S.frozen_delta hu hut ht l
  rw [S.mean_drift hu hut ht hc l,add_sub_cancel_left] at e
  rw [← abs_neg]
  convert e using 1
  · congr 1
    ring
  · ring

/-- Compose the legal pairs of rounds. Contraction prevents amplification
    of the accumulated amplitude error. -/
theorem iterate (hN : 4*b+2 ≤ N) (m : ℕ) (ht : (m:ℝ)*(2*dt N) ≤ T) :
    ∃ p : State, 0 ≤ p ∧ Path (Step N b) (mass init) (2*m) (fun l => p l ^ 2) ∧
      err b p (S.x ((m:ℝ)*(2*dt N))) ≤ (m:ℝ)*(E b*dt N^2) := by
  have hh := (dt_info (N:=N) (by omega)).1
  induction m with
  | zero =>
    have ht' : 0 ≤ T := by simpa using ht
    have e : (fun l => S.x 0 l ^ 2) = mass init := by
      funext l
      simp only [S.start,mass,init]
      split <;> simp
    refine ⟨S.x 0,fun l => (S.rangeX 0 ⟨le_rfl,ht'⟩ l).1,?_,?_⟩
    · rw [e,Nat.mul_zero]
      exact .start
    · simp [err,energy]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    obtain ⟨p,_,path,hprev⟩ := ih (by linarith)
    obtain ⟨v,hv,hlocal⟩ := S.one_tick hN ((m:ℝ)*(2*dt N)) (by positivity) ht
    obtain ⟨r,hs,hq⟩ := physical N b hv p
    let q := march (angles N b) v p
    have hz : angles N b b = 0 := by simp [angles]
    refine ⟨q,fun l => Real.sqrt_nonneg _,?_,?_⟩
    · rw [show 2*m.succ = 2*m+1+1 by omega]
      exact (path.next hs).next hq
    · rw [Nat.cast_succ,add_mul,one_mul,add_mul,one_mul]
      exact (err_triangle b q _ _).trans
        (add_le_add ((contract (angles N b) hz hv p _).trans hprev) hlocal)

def uniformK (b : ℕ) (T : ℝ) := T/2*E b + 4*bound b

theorem sample (hT : 0 ≤ T) (hN : 4*b+2 ≤ N) :
    ∃ (m : ℕ) (p : State), (m:ℝ) ≤ T*√(N:ℝ) ∧ 0 ≤ p ∧
      Path (Step N b) (mass init) m (fun l => p l^2) ∧
      ∀ l ≤ b, |p l-S.x T l| ≤ uniformK b T * dt N := by
  let m := ⌊T*√(N:ℝ)/2⌋₊
  obtain ⟨hh,_,hinv,_⟩ := dt_info (N:=N) (by omega)
  have hfloor : (m:ℝ) ≤ T*√(N:ℝ)/2 := Nat.floor_le (by positivity)
  have hfloor' : T*√(N:ℝ)/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have he : T*√(N:ℝ)/2*dt N = T/2 := by
    linear_combination T/2 * hinv
  have hmt : (m:ℝ)*dt N ≤ T/2 := (mul_le_mul_of_nonneg_right hfloor hh.le).trans_eq he
  have ht : (m:ℝ)*(2*dt N) ≤ T := by linarith
  have hg : T - (m:ℝ)*(2*dt N) ≤ 2*dt N := by
    linarith [mul_le_mul_of_nonneg_right hfloor'.le hh.le]
  obtain ⟨p,hp,path,herr⟩ := S.iterate hN m ht
  refine ⟨2*m,p,by push_cast; linarith,hp,path,?_⟩
  intro l hl
  let u := (m:ℝ)*(2*dt N)
  have he₁ : |p l-S.x u l| ≤ T/2 * E b * dt N := by
    apply ((err_coord hl p (S.x u)).trans herr).trans
    have ef := Epos b
    nlinarith only [mul_le_mul_of_nonneg_right hmt (show 0 ≤ E b * dt N by positivity)]
  have hk := bound_ge b
  have he₂ : |S.x u l-S.x T l| ≤ 4*bound b*dt N := by
    rw [abs_sub_comm]
    exact (S.lip (a:=u) (by unfold u; positivity) ht le_rfl l).trans
      ((mul_le_mul_of_nonneg_left hg (show 0 ≤ 2*bound b by linarith)).trans_eq (by ring))
  have h := abs_add he₁ he₂
  rw [sub_add_sub_cancel] at h
  exact h.trans_eq (by unfold uniformK; ring)

theorem near_endpoint (ha : a < L) (hb : L ≤ b) (hT : 0 ≤ T)
    (hz : ∀ l ≤ a, S.x T l = 0) (hm : 0 < S.x T L) :
    ∀ᶠ N in atTop, Near N a b L T ((S.x T L/2)^2) (((a:ℝ)+1)*(uniformK b T)^2) := by
  have hlim : Tendsto (fun N : ℕ => uniformK b T * dt N) atTop (𝓝 0) := by
    have h := ((Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).inv_tendsto_atTop).const_mul (uniformK b T)
    simpa [dt,Function.comp_def] using h
  filter_upwards [eventually_ge_atTop (4*b+2),hlim.eventually (gt_mem_nhds
    (show 0 < S.x T L/2 by positivity))] with N hN he
  obtain ⟨m,p,ht,hp,path,he'⟩ := S.sample hT hN
  refine ⟨m,fun i => p i ^ 2,path,ht,fun i => sq_nonneg _,?_,?_⟩
  · have h := (abs_le.mp (he' L hb)).1
    change uniformK b T * dt N < S.x T L/2 at he
    exact pow_le_pow_left₀ (by positivity) (by linarith : S.x T L/2 ≤ p L) 2
  · calc
      _ ≤ ∑ _i ∈ range (a+1), (uniformK b T * dt N)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : i ≤ a := Nat.le_of_lt_succ (mem_range.mp hi)
        have e := he' i (by omega)
        rw [hz i hi',sub_zero] at e
        rw [← sq_abs (p i)]
        exact pow_le_pow_left₀ (abs_nonneg _) e _
      _ = _ := by
        simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        rw [mul_pow,dt,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
        ring

end Schedule

/-- Transfer for any such schedule (in particular, one attaining transfer time).
The depth refers to the finite program in the paper. -/
theorem pc_transfer (ha : a < L) (hb : L ≤ b) (hT : 0 ≤ T)
    (S : Schedule b T) (hz : ∀ l ≤ a, S.x T l = 0)
    (hm : 1/((b:ℝ)-a) ≤ S.x T L ^ 2) :
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, Decides N a b n ∧
      (n:ℝ) ≤ T*√(N:ℝ) + K*(N:ℝ) ^ ((1:ℝ)/2 - 1/(2*(L:ℝ)))) ∧
    limsup (fun N : ℕ => (depth N a b : ℝ)/√(N:ℝ)) atTop ≤ T := by
  have hba : 0 < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast (ha.trans_le hb))
  have hpos : 0 < S.x T L ^ 2 := lt_of_lt_of_le (one_div_pos.mpr hba) hm
  have hx : 0 < S.x T L := by
    have hn := (S.rangeX T ⟨hT,le_rfl⟩ L).1
    nlinarith
  have h := S.near_endpoint ha hb hT hz hx
  have hc : 0 < (S.x T L/2)^2 := by positivity
  have hd : 0 ≤ ((a:ℝ)+1)*(Schedule.uniformK b T)^2 := by positivity
  exact ⟨transfer_rate ha hb hc hd h, transfer_limit ha hb hc hd h⟩
end PC.Transfer.Sim
end

#print axioms PC.Transfer.Sim.contract
#print axioms PC.Transfer.Sim.physical
#print axioms PC.Transfer.Sim.trig
#print axioms PC.Transfer.Sim.echo_identity
#print axioms PC.Transfer.Sim.local_estimate
#print axioms PC.Transfer.Sim.average_factor
#print axioms PC.Transfer.Sim.Schedule.averaged
#print axioms PC.Transfer.Sim.Schedule.frozen_delta
#print axioms PC.Transfer.Sim.Schedule.mean_drift
#print axioms PC.Transfer.Sim.Schedule.one_tick
#print axioms PC.Transfer.Sim.Schedule.iterate
#print axioms PC.Transfer.Sim.Schedule.sample
#print axioms PC.Transfer.Sim.Schedule.near_endpoint
#print axioms PC.Transfer.Sim.pc_transfer
