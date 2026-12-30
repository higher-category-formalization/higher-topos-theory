module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Hom complexes out of a mapping cone (HTT Example 4.4.5.1 input, printed p. 303)

Step 3 of Hub #4097. Adapted from Yonoha's (uncompiled) §3 receiver code in the
[fourth comment](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4097#issuecomment-8029730315)
on Hub #4097: the cone decomposition, the sign involution, the fiber differential step and the
regrading (`coneCochainRaw`, `negOnePow_mul_self`, `cochainSignEquiv`, `coneCochainSigned`,
`fibHomStep`, `cochainRegrade`) follow that code closely. For a cochain
map `f : U ⟶ V` in a preadditive category with binary biproducts and a test complex `W`, the stock
cone decomposition `γ ↦ (inr^* γ, inl^* γ)` of `Hom^q(Cone f, W)` (inverse `descCochain`), with the
sign `(-1)^q` on the second coordinate, is an isomorphism of cochain complexes of abelian groups

  `homConeIso f : Hom(Cone f, W) ≅ Fib(f^*)`,

where `Fib(f^*)^q = Hom^q(V, W) × Hom^{q-1}(U, W)` with `d(β, h) = (δβ, f^*β - δh)` (`fibHom`).
The differential equation is `coneCochainSigned_δ`, from the stock `mappingCone.δ_descCochain`;
the first projection is `inr^*` (`homConeIso_hom_f_fst`) and the second coordinate of
`descCochain a b` is `(-1)^q a` (`homConeIso_hom_f_descCochain`).

The isomorphism is natural in `W` (`homConeIso_hom_naturality`) and its first coordinate is
`inr^*` (`homConeIso_hom_fibHomFst`). Covariantly, for `g : U ⟶ V` and the stock mapping cocone
`Fib g = Cone(g)[-1]`, `z ↦ (fst_* z, -snd_* z)` is an isomorphism

  `homCoconeIso g : Hom(W, Fib g) ≅ Fib(g_*)`,

with `Fib(g_*)^q = Hom^q(W, U) × Hom^{q-1}(W, V)` and `d(α, η) = (δα, g_*α - δη)` (`fibHomCov`),
from the stock `mappingCocone.δ_liftCochain`; the sign converts the stock `snd` into the fiber
coordinate. It is natural in `W` (`homCoconeIso_hom_naturality`) with first coordinate `fst_*`
(`homCoconeIso_hom_fibHomCovFst`). The application of `Γ T` is in
`HigherToposTheory.Chapter4.DoldKanHomConeFibers`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CochainComplex CochainComplex.HomComplex

noncomputable section
universe u v
namespace HigherToposTheory.HomComplexConeFiber
variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C]
  {U V W : CochainComplex C ℤ} (f : U ⟶ V)

/-- The stock cone decomposition `γ ↦ (inr^* γ, inl^* γ)` with inverse `descCochain`. -/
def coneCochainRaw (m q : ℤ) (hm : m + 1 = q) :
    Cochain (mappingCone f) W q ≃+
      (Cochain V W q × Cochain U W m) where
  toFun z := ((Cochain.ofHom (mappingCone.inr f)).comp z (zero_add q),
    (mappingCone.inl f).comp z (by omega))
  invFun z := mappingCone.descCochain f z.2 z.1 hm
  left_inv z :=
    (mappingCone.ext_cochain_from_iff f m q hm).2 ⟨by simp, by simp⟩
  right_inv z := by
    rcases z with ⟨b,a⟩
    simp
  map_add' x y := by
    apply Prod.ext <;> simp [Cochain.comp_add]

theorem negOnePow_mul_self (q : ℤ) :
    q.negOnePow * q.negOnePow = 1 := by
  rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]

/-- Multiplication by the sign `(-1)^q`, an involution. -/
def cochainSignEquiv (q : ℤ) (X Y : CochainComplex C ℤ) (p : ℤ) :
    Cochain X Y p ≃+ Cochain X Y p where
  toFun x := q.negOnePow • x
  invFun x := q.negOnePow • x
  left_inv x := by
    change q.negOnePow • q.negOnePow • x = x
    rw [smul_smul, negOnePow_mul_self, one_smul]
  right_inv x := by
    change q.negOnePow • q.negOnePow • x = x
    rw [smul_smul, negOnePow_mul_self, one_smul]
  map_add' x y := smul_add _ _ _

/-- The signed cone decomposition `γ ↦ (inr^* γ, (-1)^q inl^* γ)`. -/
def coneCochainSigned (m q : ℤ) (hm : m + 1 = q) :
    Cochain (mappingCone f) W q ≃+
      (Cochain V W q × Cochain U W m) :=
  (coneCochainRaw (W := W) f m q hm).trans
    (AddEquiv.prodCongr (AddEquiv.refl _) (cochainSignEquiv q U W m))

/-- The mapping-fiber differential `(β, h) ↦ (δβ, f^*β - δh)` with separate degrees. -/
def fibHomStep (m q q' : ℤ) :
    (Cochain V W q × Cochain U W m) →+
      (Cochain V W q' × Cochain U W q) where
  toFun z := (δ q q' z.1,
    (Cochain.ofHom f).comp z.1 (zero_add q) - δ m q z.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, Cochain.comp_add, δ_add]; abel

theorem coneCochainSigned_apply (m q : ℤ) (hm : m + 1 = q) (γ : Cochain (mappingCone f) W q) :
    coneCochainSigned f m q hm γ = ((Cochain.ofHom (mappingCone.inr f)).comp γ (zero_add q),
      q.negOnePow • (mappingCone.inl f).comp γ (by omega)) :=
  rfl

theorem coneCochainSigned_descCochain (m q : ℤ) (hm : m + 1 = q) (a : Cochain U W m)
    (b : Cochain V W q) :
    coneCochainSigned f m q hm (mappingCone.descCochain f a b hm) = (b, q.negOnePow • a) := by
  rw [coneCochainSigned_apply]
  ext1
  · simp
  · simp

omit [HasBinaryBiproducts C] in
theorem fibHomStep_apply (m q q' : ℤ) (z : Cochain V W q × Cochain U W m) :
    fibHomStep f m q q' z = (δ q q' z.1, (Cochain.ofHom f).comp z.1 (zero_add q) - δ m q z.2) :=
  rfl

/-- The signed cone decomposition intertwines the Hom-complex differential of `Cone f` with the
mapping-fiber differential of `f^*` (adapted from the §3 receiver code on Hub #4097). -/
theorem coneCochainSigned_δ (m q q' : ℤ) (hm : m + 1 = q) (hq' : q + 1 = q')
    (γ : Cochain (mappingCone f) W q) :
    coneCochainSigned f q q' hq' (δ q q' γ) =
      fibHomStep f m q q' (coneCochainSigned f m q hm γ) := by
  obtain ⟨⟨b, a⟩, rfl⟩ := (coneCochainRaw (W := W) f m q hm).symm.surjective γ
  change coneCochainSigned f q q' hq' (δ q q' (mappingCone.descCochain f a b hm)) =
    fibHomStep f m q q' (coneCochainSigned f m q hm (mappingCone.descCochain f a b hm))
  rw [mappingCone.δ_descCochain f a b hm q' hq']
  change coneCochainSigned f q q' hq' (mappingCone.descCochain f
      (δ m q a + q'.negOnePow • (Cochain.ofHom f).comp b (zero_add q)) (δ q q' b) hq') = _
  rw [coneCochainSigned_descCochain, coneCochainSigned_descCochain, fibHomStep_apply]
  have hs : q'.negOnePow = -q.negOnePow := by rw [← hq', Int.negOnePow_succ]
  ext1
  · rfl
  · dsimp only
    rw [smul_add, smul_smul, negOnePow_mul_self, one_smul, δ_units_smul, hs, Units.neg_smul]
    abel


/-- Regrading of cochains along an equality of degrees. -/
def cochainRegrade (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p') :
    Cochain X Y p ≃+ Cochain X Y p' := by
  subst h
  exact AddEquiv.refl _

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_δ (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p') (n : ℤ)
    (z : Cochain X Y n) : cochainRegrade X Y h (δ n p z) = δ n p' z := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem δ_cochainRegrade (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p') (m : ℤ)
    (z : Cochain X Y p) : δ p' m (cochainRegrade X Y h z) = δ p m z := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_comp {X Y Z : CochainComplex C ℤ} {a b p p' : ℤ} (h : p = p')
    (x : Cochain X Y a) (y : Cochain Y Z b) (hp : a + b = p) :
    cochainRegrade X Z h (x.comp y hp) = x.comp y (hp.trans h) := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_smul (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p') (u : ℤˣ)
    (z : Cochain X Y p) : cochainRegrade X Y h (u • z) = u • cochainRegrade X Y h z := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_sub (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p')
    (z z' : Cochain X Y p) :
    cochainRegrade X Y h (z - z') = cochainRegrade X Y h z - cochainRegrade X Y h z' :=
  map_sub _ _ _

omit [HasBinaryBiproducts C] in
theorem cochainRegrade_comp_ofHom {X Y Y' : CochainComplex C ℤ} {p p' : ℤ} (h : p = p')
    (z : Cochain X Y p) (w : Y ⟶ Y') :
    (cochainRegrade X Y h z).comp (Cochain.ofHom w) (add_zero p') =
      cochainRegrade X Y' h (z.comp (Cochain.ofHom w) (add_zero p)) := by
  subst h; rfl

omit [HasBinaryBiproducts C] in
theorem ofHom_comp_cochainRegrade {X X' Y : CochainComplex C ℤ} {p p' : ℤ} (h : p = p')
    (w : X' ⟶ X) (z : Cochain X Y p) :
    (Cochain.ofHom w).comp (cochainRegrade X Y h z) (zero_add p') =
      cochainRegrade X' Y h ((Cochain.ofHom w).comp z (zero_add p)) := by
  subst h; rfl

variable (W) in
/-- The differential of the mapping fiber of `f^* : Hom(V, W) ⟶ Hom(U, W)`:
`(β, h) ↦ (δβ, f^*β - δh)`. -/
def fibHomD (i j : ℤ) (hij : i + 1 = j) :
    (Cochain V W i × Cochain U W (i - 1)) →+ (Cochain V W j × Cochain U W (j - 1)) :=
  ((AddEquiv.refl _).prodCongr (cochainRegrade U W (show i = j - 1 by omega))).toAddMonoidHom.comp
    (fibHomStep f (i - 1) i j)

variable (W) in
/-- The mapping fiber `Fib(f^*)` of `f^* : Hom(V, W) ⟶ Hom(U, W)`, with
`Fib(f^*)^q = Hom^q(V, W) × Hom^{q-1}(U, W)` and `d(β, h) = (δβ, f^*β - δh)`. -/
def fibHom : CochainComplex AddCommGrpCat.{v} ℤ where
  X q := AddCommGrpCat.of (Cochain V W q × Cochain U W (q - 1))
  d i j := if hij : i + 1 = j then AddCommGrpCat.ofHom (fibHomD W f i j hij) else 0
  shape i j hij := dite_eq_right (by simpa using hij)
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    rw [dite_eq_left hij, dite_eq_left hjk]
    ext ⟨b, a⟩ : 2
    refine Prod.ext ?_ ?_
    · exact δ_δ _ _ _ _
    · change cochainRegrade U W _ ((Cochain.ofHom f).comp (δ i j b) (zero_add j) -
        δ (j - 1) j
          (cochainRegrade U W _ ((Cochain.ofHom f).comp b (zero_add i) - δ (i - 1) i a))) = 0
      rw [δ_cochainRegrade, δ_sub, δ_δ, sub_zero, δ_ofHom_comp, sub_self, map_zero]


theorem coneCochainSigned_regrade (i j : ℤ) (hij : i + 1 = j) (hj : j - 1 + 1 = j)
    (z : Cochain (mappingCone f) W j) :
    coneCochainSigned f (j - 1) j hj z =
      ((AddEquiv.refl _).prodCongr (cochainRegrade U W (show i = j - 1 by omega)))
        (coneCochainSigned f i j hij z) := by
  rw [coneCochainSigned_apply, coneCochainSigned_apply]
  ext1
  · rfl
  · change _ = cochainRegrade U W _ (j.negOnePow • (mappingCone.inl f).comp z _)
    rw [cochainRegrade_smul, cochainRegrade_comp]

/-- **Contravariant Hom-complex cone/fiber isomorphism.** For a cochain map `f : U ⟶ V` and a test
complex `W`, `γ ↦ (inr^* γ, (-1)^q inl^* γ)` is an isomorphism of cochain complexes of abelian
groups `Hom(Cone f, W) ≅ Fib(f^*)` (adapted from the §3 receiver code on Hub #4097). -/
def homConeIso : HomComplex (mappingCone f) W ≅ fibHom W f :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ (coneCochainSigned f (q - 1) q (by omega)).toAddCommGrpIso) (by
      intro i j hij
      simp only [ComplexShape.up_Rel] at hij
      ext γ : 2
      change (fibHom W f).d i j (coneCochainSigned f (i - 1) i (by omega) γ) =
        coneCochainSigned f (j - 1) j (by omega) (δ i j γ)
      rw [show (fibHom W f).d i j = AddCommGrpCat.ofHom (fibHomD W f i j hij) from
        dite_eq_left hij]
      change ((AddEquiv.refl _).prodCongr (cochainRegrade U W _))
        (fibHomStep f (i - 1) i j (coneCochainSigned f (i - 1) i _ γ)) = _
      rw [← coneCochainSigned_δ f (i - 1) i j (by omega) hij,
        coneCochainSigned_regrade f i j hij (by omega)])

/-- The cone/fiber isomorphism is compatible with the projections to `Hom(V, W)`. -/
theorem homConeIso_hom_f_fst (q : ℤ) (γ : Cochain (mappingCone f) W q) :
    ((homConeIso f).hom.f q γ).1 = (Cochain.ofHom (mappingCone.inr f)).comp γ (zero_add q) :=
  rfl

/-- The second coordinate of the cone/fiber isomorphism on `descCochain a b` is `(-1)^q a`. -/
theorem homConeIso_hom_f_descCochain (q : ℤ) (a : Cochain U W (q - 1)) (b : Cochain V W q) :
    (homConeIso f).hom.f q (mappingCone.descCochain f a b (by omega)) = (b, q.negOnePow • a) :=
  coneCochainSigned_descCochain f (q - 1) q (by omega) a b


/-! ### Functoriality of Hom complexes and naturality of the cone/fiber isomorphism -/

omit [HasBinaryBiproducts C] in
variable (W) in
/-- Precomposition `f^* : Hom(V, W) ⟶ Hom(U, W)` with a cochain map `f : U ⟶ V`, as a map of
cochain complexes of abelian groups. -/
def homComplexPrecomp : HomComplex V W ⟶ HomComplex U W where
  f n := AddCommGrpCat.ofHom
    { toFun z := (Cochain.ofHom f).comp z (zero_add n)
      map_zero' := Cochain.comp_zero _ _
      map_add' z₁ z₂ := Cochain.comp_add _ z₁ z₂ _ }
  comm' n m _ := by
    ext z
    exact δ_ofHom_comp f z m

omit [HasBinaryBiproducts C] in
variable (W) in
@[simp]
theorem homComplexPrecomp_f_apply (n : ℤ) (z : Cochain V W n) :
    (homComplexPrecomp W f).f n z = (Cochain.ofHom f).comp z (zero_add n) := rfl

omit [HasBinaryBiproducts C] in
variable (W) in
/-- Postcomposition `g_* : Hom(W, U) ⟶ Hom(W, V)` with a cochain map `g : U ⟶ V`. -/
def homComplexPostcomp (g : U ⟶ V) : HomComplex W U ⟶ HomComplex W V where
  f n := AddCommGrpCat.ofHom
    { toFun z := z.comp (Cochain.ofHom g) (add_zero n)
      map_zero' := Cochain.zero_comp _ _
      map_add' z₁ z₂ := Cochain.add_comp z₁ z₂ _ _ }
  comm' n m _ := by
    ext z
    exact δ_comp_ofHom z g m

omit [HasBinaryBiproducts C] in
variable (W) in
@[simp]
theorem homComplexPostcomp_f_apply (g : U ⟶ V) (n : ℤ) (z : Cochain W U n) :
    (homComplexPostcomp W g).f n z = z.comp (Cochain.ofHom g) (add_zero n) := rfl

variable (W) in
/-- The projection `Fib(f^*) ⟶ Hom(V, W)`, `(β, h) ↦ β`. -/
def fibHomFst : fibHom W f ⟶ HomComplex V W where
  f q := AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    ext ⟨b, a⟩ : 2
    change δ i j b = ((fibHom W f).d i j (b, a)).1
    rw [show (fibHom W f).d i j = AddCommGrpCat.ofHom (fibHomD W f i j hij) from dite_eq_left hij]
    rfl

/-- Postcomposition `Fib(f^*_W) ⟶ Fib(f^*_{W'})` with a test-complex map `w : W ⟶ W'`,
`(β, h) ↦ (w ∘ β, w ∘ h)`. -/
def fibHomMap {W' : CochainComplex C ℤ} (w : W ⟶ W') : fibHom W f ⟶ fibHom W' f where
  f q := AddCommGrpCat.ofHom
    (((homComplexPostcomp V w).f q).hom.prodMap ((homComplexPostcomp U w).f (q - 1)).hom)
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    ext ⟨b, a⟩ : 2
    rw [show (fibHom W f).d i j = AddCommGrpCat.ofHom (fibHomD W f i j hij) from dite_eq_left hij,
      show (fibHom W' f).d i j = AddCommGrpCat.ofHom (fibHomD W' f i j hij) from dite_eq_left hij]
    change (δ i j (b.comp (Cochain.ofHom w) (add_zero i)),
        cochainRegrade U W' _ ((Cochain.ofHom f).comp (b.comp (Cochain.ofHom w) (add_zero i))
          (zero_add i) - δ (i - 1) i (a.comp (Cochain.ofHom w) (add_zero (i - 1))))) =
      ((δ i j b).comp (Cochain.ofHom w) (add_zero j),
        (cochainRegrade U W _ ((Cochain.ofHom f).comp b (zero_add i) - δ (i - 1) i a)).comp
          (Cochain.ofHom w) (add_zero (j - 1)))
    rw [δ_comp_ofHom, δ_comp_ofHom]
    refine Prod.ext rfl ?_
    dsimp only
    rw [cochainRegrade_comp_ofHom, Cochain.sub_comp, Cochain.comp_assoc_of_first_is_zero_cochain]

/-- **The cone/fiber isomorphism is compatible with the projections to `Hom(V, W)`**: its first
coordinate is the precomposition `inr^*` with the cone inclusion. -/
theorem homConeIso_hom_fibHomFst :
    (homConeIso (W := W) f).hom ≫ fibHomFst W f = homComplexPrecomp W (mappingCone.inr f) := by
  ext q : 1
  refine AddCommGrpCat.ext fun γ ↦ ?_
  rfl

/-- **Naturality of the cone/fiber isomorphism in the test complex.** For every cochain map
`w : W ⟶ W'`, composing with `w` commutes with `Hom(Cone f, -) ≅ Fib(f^*)`. -/
theorem homConeIso_hom_naturality {W' : CochainComplex C ℤ} (w : W ⟶ W') :
    homComplexPostcomp (mappingCone f) w ≫ (homConeIso (W := W') f).hom =
      (homConeIso (W := W) f).hom ≫ fibHomMap f w := by
  ext q : 1
  refine AddCommGrpCat.ext fun γ ↦ ?_
  change coneCochainSigned f (q - 1) q (by omega) (γ.comp (Cochain.ofHom w) (add_zero q)) =
    ((coneCochainSigned f (q - 1) q (by omega) γ).1.comp (Cochain.ofHom w) (add_zero q),
      (coneCochainSigned f (q - 1) q (by omega) γ).2.comp (Cochain.ofHom w) (add_zero (q - 1)))
  rw [coneCochainSigned_apply, coneCochainSigned_apply]
  refine Prod.ext ?_ ?_
  · exact (Cochain.comp_assoc_of_third_is_zero_cochain _ _ _ (zero_add q)).symm
  · dsimp only
    rw [Cochain.units_smul_comp, Cochain.comp_assoc_of_third_is_zero_cochain]

/-! ### The covariant counterpart: Hom complexes into the mapping cocone -/

section Covariant

variable (g : U ⟶ V)

/-- Two cochains into the stock mapping cocone `Fib(g) = Cone(g)[-1]` agree if their compositions
with `fst : Fib(g) ⟶ U` and `snd ∈ Hom^{-1}(Fib(g), V)` agree. -/
theorem ext_cochain_to_mappingCocone {n m : ℤ} (hm : n + -1 = m)
    {γ₁ γ₂ : Cochain W (mappingCocone g) n}
    (h₁ : γ₁.comp (Cochain.ofHom (mappingCocone.fst g)) (add_zero n) =
      γ₂.comp (Cochain.ofHom (mappingCocone.fst g)) (add_zero n))
    (h₂ : γ₁.comp (mappingCocone.snd g) hm = γ₂.comp (mappingCocone.snd g) hm) : γ₁ = γ₂ := by
  ext p q hpq
  have e₁ (γ : Cochain W (mappingCocone g) n) :
      γ.v p q hpq ≫ (mappingCocone.fst g).f q =
        (γ.comp (Cochain.ofHom (mappingCocone.fst g)) (add_zero n)).v p q hpq := by
    simp
  have e₂ (γ : Cochain W (mappingCocone g) n) :
      γ.v p q hpq ≫ (mappingCocone.snd g).v q (q + -1) rfl =
        (γ.comp (mappingCocone.snd g) hm).v p (q + -1) (by omega) := by
    rw [Cochain.comp_v _ _ hm p q (q + -1) hpq rfl]
  rw [← Category.comp_id (γ₁.v p q hpq), ← Category.comp_id (γ₂.v p q hpq),
    ← mappingCocone.id_X g q (q + -1) rfl, Preadditive.comp_add, Preadditive.comp_add,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc, e₁, e₁, e₂, e₂, h₁,
    h₂]

theorem comp_inl_comp_fst {n : ℤ} (γ : Cochain W U n) :
    (γ.comp (mappingCocone.inl g) (add_zero n)).comp (Cochain.ofHom (mappingCocone.fst g))
      (add_zero n) = γ := by
  ext p q hpq
  simp

theorem comp_inl_comp_snd {n m : ℤ} (γ : Cochain W U n) (hm : n + -1 = m) :
    (γ.comp (mappingCocone.inl g) (add_zero n)).comp (mappingCocone.snd g) hm = 0 := by
  ext p q hpq
  rw [Cochain.comp_v _ _ hm p (p + n) q rfl (by omega), Cochain.comp_zero_cochain_v,
    Category.assoc, mappingCocone.inl_v_snd_v, Limits.comp_zero, Cochain.zero_v]

theorem comp_inr_comp_fst {m n : ℤ} (γ : Cochain W V m) (hn : m + 1 = n) :
    (γ.comp (mappingCocone.inr g).1 hn).comp (Cochain.ofHom (mappingCocone.fst g))
      (add_zero n) = 0 := by
  ext p q hpq
  rw [Cochain.comp_zero_cochain_v, Cochain.ofHom_v,
    Cochain.comp_v _ _ hn p (q - 1) q (by omega) (by omega),
    Category.assoc, mappingCocone.inr_v_fst_f, Limits.comp_zero, Cochain.zero_v]

theorem comp_inr_comp_snd {m n : ℤ} (γ : Cochain W V m) (hn : m + 1 = n) (hm : n + -1 = m) :
    (γ.comp (mappingCocone.inr g).1 hn).comp (mappingCocone.snd g) hm = γ := by
  ext p q hpq
  rw [Cochain.comp_v _ _ hm p (q + 1) q (by omega) (by omega),
    Cochain.comp_v _ _ hn p q (q + 1) hpq rfl, Category.assoc, mappingCocone.inr_v_snd_v,
    Category.comp_id]

/-- The covariant cocone decomposition `z ↦ (fst_* z, -snd_* z)` of `Hom^q(W, Fib g)`, with
inverse `(α, η) ↦ liftCochain α (-η)`. -/
def coconeCochainSigned (m q : ℤ) (hm : m + 1 = q) :
    Cochain W (mappingCocone g) q ≃+ (Cochain W U q × Cochain W V m) where
  toFun z := (z.comp (Cochain.ofHom (mappingCocone.fst g)) (add_zero q),
    -z.comp (mappingCocone.snd g) (show q + -1 = m by omega))
  invFun z := mappingCocone.liftCochain g z.1 (-z.2) hm
  left_inv z := ext_cochain_to_mappingCocone g (show q + -1 = m by omega) (by simp) (by simp)
  right_inv z := by
    rcases z with ⟨a, b⟩
    simp
  map_add' x y := by
    apply Prod.ext
    · simp [Cochain.add_comp]
    · simp [Cochain.add_comp]
      abel

theorem coconeCochainSigned_apply (m q : ℤ) (hm : m + 1 = q) (z : Cochain W (mappingCocone g) q) :
    coconeCochainSigned g m q hm z = (z.comp (Cochain.ofHom (mappingCocone.fst g)) (add_zero q),
      -z.comp (mappingCocone.snd g) (show q + -1 = m by omega)) :=
  rfl

/-- The covariant mapping-fiber differential `(α, η) ↦ (δα, g_*α - δη)` with separate degrees. -/
def fibHomCovStep (m q q' : ℤ) :
    (Cochain W U q × Cochain W V m) →+ (Cochain W U q' × Cochain W V q) where
  toFun z := (δ q q' z.1, z.1.comp (Cochain.ofHom g) (add_zero q) - δ m q z.2)
  map_zero' := by simp
  map_add' x y := by
    apply Prod.ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, Cochain.add_comp, δ_add]; abel

omit [HasBinaryBiproducts C] in
theorem fibHomCovStep_apply (m q q' : ℤ) (z : Cochain W U q × Cochain W V m) :
    fibHomCovStep g m q q' z =
      (δ q q' z.1, z.1.comp (Cochain.ofHom g) (add_zero q) - δ m q z.2) :=
  rfl

/-- The covariant cocone decomposition intertwines the Hom-complex differential of `Fib g` with
the mapping-fiber differential of `g_*`; no sign appears in this coordinate convention. -/
theorem coconeCochainSigned_δ (m q q' : ℤ) (hm : m + 1 = q) (hq' : q + 1 = q')
    (z : Cochain W (mappingCocone g) q) :
    coconeCochainSigned g q q' hq' (δ q q' z) =
      fibHomCovStep g m q q' (coconeCochainSigned g m q hm z) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (coconeCochainSigned (W := W) g m q hm).symm.surjective z
  have hs : (coconeCochainSigned (W := W) g m q hm).symm (a, b) =
      mappingCocone.liftCochain g a (-b) hm := rfl
  rw [AddEquiv.apply_symm_apply, fibHomCovStep_apply, hs, coconeCochainSigned_apply]
  rw [mappingCocone.δ_liftCochain g a (-b) hm q' hq']
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [Cochain.sub_comp, comp_inl_comp_fst, comp_inr_comp_fst, sub_zero]
  · dsimp only
    rw [Cochain.sub_comp, comp_inl_comp_snd, comp_inr_comp_snd _ _ _ (by omega), δ_neg]
    abel

variable (W) in
/-- The differential of the mapping fiber of `g_* : Hom(W, U) ⟶ Hom(W, V)`:
`(α, η) ↦ (δα, g_*α - δη)`. -/
def fibHomCovD (i j : ℤ) (hij : i + 1 = j) :
    (Cochain W U i × Cochain W V (i - 1)) →+ (Cochain W U j × Cochain W V (j - 1)) :=
  ((AddEquiv.refl _).prodCongr (cochainRegrade W V (show i = j - 1 by omega))).toAddMonoidHom.comp
    (fibHomCovStep g (i - 1) i j)

variable (W) in
/-- The mapping fiber `Fib(g_*)` of `g_* : Hom(W, U) ⟶ Hom(W, V)`, with
`Fib(g_*)^q = Hom^q(W, U) × Hom^{q-1}(W, V)` and `d(α, η) = (δα, g_*α - δη)`. -/
def fibHomCov : CochainComplex AddCommGrpCat.{v} ℤ where
  X q := AddCommGrpCat.of (Cochain W U q × Cochain W V (q - 1))
  d i j := if hij : i + 1 = j then AddCommGrpCat.ofHom (fibHomCovD W g i j hij) else 0
  shape i j hij := dite_eq_right (by simpa using hij)
  d_comp_d' i j k hij hjk := by
    simp only [ComplexShape.up_Rel] at hij hjk
    rw [dite_eq_left hij, dite_eq_left hjk]
    ext ⟨a, b⟩ : 2
    refine Prod.ext ?_ ?_
    · exact δ_δ _ _ _ _
    · change cochainRegrade W V _ ((δ i j a).comp (Cochain.ofHom g) (add_zero j) -
        δ (j - 1) j
          (cochainRegrade W V _ (a.comp (Cochain.ofHom g) (add_zero i) - δ (i - 1) i b))) = 0
      rw [δ_cochainRegrade, δ_sub, δ_δ, sub_zero, δ_comp_ofHom, sub_self, map_zero]

theorem coconeCochainSigned_regrade (i j : ℤ) (hij : i + 1 = j) (hj : j - 1 + 1 = j)
    (z : Cochain W (mappingCocone g) j) :
    coconeCochainSigned g (j - 1) j hj z =
      ((AddEquiv.refl _).prodCongr (cochainRegrade W V (show i = j - 1 by omega)))
        (coconeCochainSigned g i j hij z) := by
  rw [coconeCochainSigned_apply, coconeCochainSigned_apply]
  ext1
  · rfl
  · change _ = cochainRegrade W V _ (-z.comp (mappingCocone.snd g) _)
    rw [map_neg, cochainRegrade_comp]

/-- **Covariant Hom-complex fiber isomorphism.** For a cochain map `g : U ⟶ V` and a test complex
`W`, `z ↦ (fst_* z, -snd_* z)` is an isomorphism of cochain complexes of abelian groups
`Hom(W, Fib g) ≅ Fib(g_*)`, where `Fib g` is the stock mapping cocone `Cone(g)[-1]`. The sign on
the second coordinate converts the stock `snd` into the coordinate `h` of
`d(x, h) = (dx, g x - dh)`. -/
def homCoconeIso : HomComplex W (mappingCocone g) ≅ fibHomCov W g :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ (coconeCochainSigned g (q - 1) q (by omega)).toAddCommGrpIso) (by
      intro i j hij
      simp only [ComplexShape.up_Rel] at hij
      ext z : 2
      change (fibHomCov W g).d i j (coconeCochainSigned g (i - 1) i (by omega) z) =
        coconeCochainSigned g (j - 1) j (by omega) (δ i j z)
      rw [show (fibHomCov W g).d i j = AddCommGrpCat.ofHom (fibHomCovD W g i j hij) from
        dite_eq_left hij]
      change ((AddEquiv.refl _).prodCongr (cochainRegrade W V _))
        (fibHomCovStep g (i - 1) i j (coconeCochainSigned g (i - 1) i _ z)) = _
      rw [← coconeCochainSigned_δ g (i - 1) i j (by omega) hij,
        coconeCochainSigned_regrade g i j hij (by omega)])

theorem homCoconeIso_hom_f_apply (q : ℤ) (z : Cochain W (mappingCocone g) q) :
    (homCoconeIso (W := W) g).hom.f q z =
      (z.comp (Cochain.ofHom (mappingCocone.fst g)) (add_zero q),
        -z.comp (mappingCocone.snd g) (show q + -1 = q - 1 by omega)) :=
  rfl

variable (W) in
/-- The projection `Fib(g_*) ⟶ Hom(W, U)`, `(α, η) ↦ α`. -/
def fibHomCovFst : fibHomCov W g ⟶ HomComplex W U where
  f q := AddCommGrpCat.ofHom (AddMonoidHom.fst _ _)
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    ext ⟨a, b⟩ : 2
    change δ i j a = ((fibHomCov W g).d i j (a, b)).1
    rw [show (fibHomCov W g).d i j = AddCommGrpCat.ofHom (fibHomCovD W g i j hij) from
      dite_eq_left hij]
    rfl

/-- Precomposition `Fib(g_*)_W ⟶ Fib(g_*)_{W'}` with a test-complex map `w : W' ⟶ W`. -/
def fibHomCovMap {W' : CochainComplex C ℤ} (w : W' ⟶ W) : fibHomCov W g ⟶ fibHomCov W' g where
  f q := AddCommGrpCat.ofHom
    (((homComplexPrecomp U w).f q).hom.prodMap ((homComplexPrecomp V w).f (q - 1)).hom)
  comm' i j hij := by
    simp only [ComplexShape.up_Rel] at hij
    ext ⟨a, b⟩ : 2
    rw [show (fibHomCov W g).d i j = AddCommGrpCat.ofHom (fibHomCovD W g i j hij) from
        dite_eq_left hij,
      show (fibHomCov W' g).d i j = AddCommGrpCat.ofHom (fibHomCovD W' g i j hij) from
        dite_eq_left hij]
    change (δ i j ((Cochain.ofHom w).comp a (zero_add i)),
        cochainRegrade W' V _ (((Cochain.ofHom w).comp a (zero_add i)).comp (Cochain.ofHom g)
          (add_zero i) - δ (i - 1) i ((Cochain.ofHom w).comp b (zero_add (i - 1))))) =
      ((Cochain.ofHom w).comp (δ i j a) (zero_add j),
        (Cochain.ofHom w).comp
          (cochainRegrade W V _ (a.comp (Cochain.ofHom g) (add_zero i) - δ (i - 1) i b))
          (zero_add (j - 1)))
    rw [δ_ofHom_comp, δ_ofHom_comp]
    refine Prod.ext rfl ?_
    dsimp only
    rw [ofHom_comp_cochainRegrade, Cochain.comp_sub, Cochain.comp_assoc_of_first_is_zero_cochain]

/-- **The covariant isomorphism is compatible with the projections to `Hom(W, U)`**: its first
coordinate is the postcomposition `fst_*` with the cocone projection. -/
theorem homCoconeIso_hom_fibHomCovFst :
    (homCoconeIso (W := W) g).hom ≫ fibHomCovFst W g =
      homComplexPostcomp W (mappingCocone.fst g) := by
  ext q : 1
  refine AddCommGrpCat.ext fun z ↦ ?_
  rfl

/-- **Naturality of the covariant isomorphism in the test complex.** -/
theorem homCoconeIso_hom_naturality {W' : CochainComplex C ℤ} (w : W' ⟶ W) :
    homComplexPrecomp (mappingCocone g) w ≫ (homCoconeIso (W := W') g).hom =
      (homCoconeIso (W := W) g).hom ≫ fibHomCovMap g w := by
  ext q : 1
  refine AddCommGrpCat.ext fun z ↦ ?_
  change coconeCochainSigned g (q - 1) q (by omega) ((Cochain.ofHom w).comp z (zero_add q)) =
    ((Cochain.ofHom w).comp (coconeCochainSigned g (q - 1) q (by omega) z).1 (zero_add q),
      (Cochain.ofHom w).comp (coconeCochainSigned g (q - 1) q (by omega) z).2 (zero_add (q - 1)))
  rw [coconeCochainSigned_apply, coconeCochainSigned_apply]
  refine Prod.ext ?_ ?_
  · exact Cochain.comp_assoc_of_first_is_zero_cochain _ _ _ (add_zero q)
  · dsimp only
    rw [Cochain.comp_neg, Cochain.comp_assoc_of_first_is_zero_cochain]

end Covariant

end HigherToposTheory.HomComplexConeFiber
