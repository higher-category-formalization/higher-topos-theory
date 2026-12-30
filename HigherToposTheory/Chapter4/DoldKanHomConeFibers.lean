module

public import HigherToposTheory.Chapter4.DoldKanMappingFibers
public import HigherToposTheory.Chapter4.HomComplexConeFiber

/-!
# Dold–Kan homotopy fibers of Hom complexes of cones and cocones (HTT 4.4.5.1 input)

Input for the finite limits and colimits clause of
[HTT Example 4.4.5.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=321) (April 9, 2017,
printed p. 303), step 3 of Hub #4097: the Dold–Kan path-object result of
`HigherToposTheory.Chapter4.DoldKanMappingFibers` applied to the Hom-complex cone/fiber
isomorphisms of `HigherToposTheory.Chapter4.HomComplexConeFiber`, in both variances.

* **Contravariant.** For a cochain map `f : U ⟶ V` and a test complex `W`, the Hom complex
  `Hom(Cone f, W)` is isomorphic to the mapping fiber `F(f^* - 0)` of
  `f^* : Hom(V, W) ⟶ Hom(U, W)` (`fibHomIsoFiberComplex`). Hence the actual projection
  `Γ T (inr^*) : Γ T Hom(Cone f, W) ⟶ Γ T Hom(V, W)` is a Kan fibration
  (`fibration_doldKanMap_homComplexPrecomp_inr`) and `Γ T Hom(Cone f, W)` is the pullback of the
  endpoints `Γ T Q(Hom(U, W)) ⟶ Γ T (Hom(U, W) × Hom(U, W))` along `Γ T (f^*, 0)`
  (`isPullback_doldKanMap_homCone`): the homotopy fiber of `Γ T f^*` over the zero vertex. The map
  into the path object sends `descCochain a b` of degree `q` to `(f^* b, 0, (-1)^q a)`
  (`homConeToPath_f_descCochain`), so the path coordinate is the cone's off-diagonal coordinate.
* **Covariant.** For `g : U ⟶ V`, the Hom complex `Hom(W, Fib g)` into the stock mapping cocone is
  isomorphic to `F(g_* - 0)` (`fibHomCovIsoFiberComplex`); `Γ T (fst_*)` is a Kan fibration
  (`fibration_doldKanMap_homComplexPostcomp_fst`) and `Γ T Hom(W, Fib g)` is the homotopy fiber of
  `Γ T g_*` over the zero vertex (`isPullback_doldKanMap_homCocone`).

Not covered: the simplicial enrichment of the composition (Hub #4095), and the comparison of these
pullbacks with (co)limits in the coherent nerve.
-/

@[expose] public section

open CategoryTheory Category Limits HomologicalComplex ZeroObject
open CochainComplex CochainComplex.HomComplex
open HigherToposTheory.DoldKanMappingFibers HigherToposTheory.HomComplexConeFiber
open SSet.modelCategoryQuillen HomotopicalAlgebra

noncomputable section

universe u v

namespace HigherToposTheory.DoldKanHomConeFibers

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {U V W : CochainComplex C ℤ}

omit [HasBinaryBiproducts C] in
private theorem homComplex_XIsoOfEq_hom_apply (X Y : CochainComplex C ℤ) {p p' : ℤ} (h : p = p')
    (z : Cochain X Y p) : ((HomComplex X Y).XIsoOfEq h).hom z = cochainRegrade X Y h z := by
  subst h; rfl

section Contravariant

variable (f : U ⟶ V)

variable (W) in
/-- `Fib(f^*)` is the mapping fiber `F(f^* - 0)` of `f^* : Hom(V, W) ⟶ Hom(U, W)` against the zero
complex: `(β, h) ↦ (β, 0, h)`. -/
def fibHomIsoFiberComplex :
    fibHom W f ≅ fiberComplex (homComplexPrecomp W f) (0 : HomologicalComplex.zero ⟶ _) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ AddEquiv.toAddCommGrpIso
      { toFun v := (v.1, 0, v.2)
        invFun v := (v.1, v.2.2)
        left_inv _ := rfl
        right_inv v := Prod.ext rfl (Prod.ext (addCommGrp_eq_zero_of_isZero (isZero_zero _) _).symm rfl)
        map_add' v w := Prod.ext rfl (Prod.ext (add_zero 0).symm rfl) }) (by
      intro i j hij
      simp only [ComplexShape.up_Rel] at hij
      ext ⟨b, a⟩ : 2
      change (fiberComplex (homComplexPrecomp W f) 0).d i j (b, 0, a) =
        (((fibHom W f).d i j (b, a)).1, 0, ((fibHom W f).d i j (b, a)).2)
      have hd : (fibHom W f).d i j = AddCommGrpCat.ofHom (fibHomD W f i j hij) := dite_eq_left hij
      refine Prod.ext ?_ (Prod.ext (addCommGrp_eq_zero_of_isZero (isZero_zero _) _) ?_)
      · rw [fiberComplex_d_apply _ _ i j hij, hd]
        rfl
      · rw [fiberComplex_d_apply_snd_snd _ _ i j hij, homComplex_XIsoOfEq_hom_apply, hd]
        show cochainRegrade U W _ ((Cochain.ofHom f).comp b (zero_add i) - (0 : Cochain U W i)) - δ (i - 1) (j - 1) a =
          cochainRegrade U W _ ((Cochain.ofHom f).comp b (zero_add i) - δ (i - 1) i a)
        rw [sub_zero, cochainRegrade_sub, cochainRegrade_δ])

variable (W) in
omit [HasBinaryBiproducts C] in
theorem fibHomIsoFiberComplex_hom_fiberFst :
    (fibHomIsoFiberComplex W f).hom ≫ fiberFst _ _ = fibHomFst W f := rfl

variable (W) in
/-- The cochain map `Hom(Cone f, W) ⟶ Q(Hom(U, W))` into the path object: the cone/fiber
isomorphism followed by `F(f^* - 0) ⟶ Q(Hom(U, W))`. -/
def homConeToPath : HomComplex (mappingCone f) W ⟶ pathComplex (HomComplex U W) :=
  (homConeIso f).hom ≫ (fibHomIsoFiberComplex W f).hom ≫ fiberToPath _ _

/-- On `descCochain a b` of degree `q`, the map into the path object is `(f^* b, 0, (-1)^q a)`:
the path coordinate is the cone's off-diagonal coordinate, with the native sign. -/
theorem homConeToPath_f_descCochain (q : ℤ) (a : Cochain U W (q - 1)) (b : Cochain V W q) :
    (homConeToPath W f).f q (mappingCone.descCochain f a b (by omega)) =
      ((Cochain.ofHom f).comp b (zero_add q), 0, q.negOnePow • a) := by
  change (fiberToPath _ _).f q ((fibHomIsoFiberComplex W f).hom.f q
    ((homConeIso f).hom.f q (mappingCone.descCochain f a b (by omega)))) = _
  rw [homConeIso_hom_f_descCochain]
  exact Prod.ext rfl (Prod.ext ((0 : HomologicalComplex.zero ⟶ HomComplex U W).f q).hom.map_zero rfl)

/-- `inr^* : Hom(Cone f, W) ⟶ Hom(V, W)` is surjective in every degree. -/
theorem homComplexPrecomp_inr_f_surjective (q : ℤ) :
    Function.Surjective ((homComplexPrecomp W (mappingCone.inr f)).f q) := fun b ↦
  ⟨mappingCone.descCochain f 0 b (show q - 1 + 1 = q by omega), by
    change (Cochain.ofHom (mappingCone.inr f)).comp _ (zero_add q) = b
    simp⟩

/-- **The cone projection is a Kan fibration.** `Γ T (inr^*) : Γ T Hom(Cone f, W) ⟶
Γ T Hom(V, W)` is a Kan fibration of the underlying simplicial sets. -/
theorem fibration_doldKanMap_homComplexPrecomp_inr :
    Fibration (Functor.whiskerRight (doldKanMap (homComplexPrecomp W (mappingCone.inr f)))
      (forget AddCommGrpCat.{v})) :=
  fibration_Γ_map _ (truncLE'Map_f_succ_surjective _ fun _ ↦
    homComplexPrecomp_inr_f_surjective f _)

variable (W) in
/-- At the cochain level, `Hom(Cone f, W)` is the pullback of the endpoints of the path object of
`Hom(U, W)` along `(f^*, 0)`, with the actual projection `inr^*`. -/
theorem isPullback_homCone :
    IsPullback (homConeToPath W f) (homComplexPrecomp W (mappingCone.inr f))
      (DoldKanMappingFibers.pathEndpoints (HomComplex U W)) (prodComplexLift (homComplexPrecomp W f) 0) := by
  refine (isPullback_fiberComplex_zero (homComplexPrecomp W f)).of_iso
    (homConeIso f ≪≫ fibHomIsoFiberComplex W f).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · simp [homConeToPath]
  · rw [← homConeIso_hom_fibHomFst, ← fibHomIsoFiberComplex_hom_fiberFst]
    simp

/-- **Contravariant Dold–Kan homotopy fiber.** `Γ T Hom(Cone f, W)` is the pullback of the endpoint
fibration `Γ T Q(Hom(U, W)) ⟶ Γ T (Hom(U, W) × Hom(U, W))` along `Γ T (f^*, 0)`, with the actual
projection `Γ T (inr^*)` to `Γ T Hom(V, W)`: it is the homotopy fiber of `Γ T f^*` over the zero
vertex. -/
theorem isPullback_doldKanMap_homCone :
    IsPullback (Functor.whiskerRight (doldKanMap (homConeToPath W f)) (forget AddCommGrpCat.{v}))
      (Functor.whiskerRight (doldKanMap (homComplexPrecomp W (mappingCone.inr f)))
        (forget AddCommGrpCat.{v}))
      (Functor.whiskerRight (doldKanMap (DoldKanMappingFibers.pathEndpoints (HomComplex U W)))
        (forget AddCommGrpCat.{v}))
      (Functor.whiskerRight (doldKanMap (prodComplexLift (homComplexPrecomp W f) 0))
        (forget AddCommGrpCat.{v})) :=
  isPullback_doldKanMap (isPullback_homCone W f)

end Contravariant

section Covariant

variable (g : U ⟶ V)

variable (W) in
/-- `Fib(g_*)` is the mapping fiber `F(g_* - 0)` of `g_* : Hom(W, U) ⟶ Hom(W, V)` against the zero
complex: `(α, η) ↦ (α, 0, η)`. -/
def fibHomCovIsoFiberComplex :
    fibHomCov W g ≅ fiberComplex (homComplexPostcomp W g) (0 : HomologicalComplex.zero ⟶ _) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ AddEquiv.toAddCommGrpIso
      { toFun v := (v.1, 0, v.2)
        invFun v := (v.1, v.2.2)
        left_inv _ := rfl
        right_inv v := Prod.ext rfl (Prod.ext (addCommGrp_eq_zero_of_isZero (isZero_zero _) _).symm rfl)
        map_add' v w := Prod.ext rfl (Prod.ext (add_zero 0).symm rfl) }) (by
      intro i j hij
      simp only [ComplexShape.up_Rel] at hij
      ext ⟨a, b⟩ : 2
      change (fiberComplex (homComplexPostcomp W g) 0).d i j (a, 0, b) =
        (((fibHomCov W g).d i j (a, b)).1, 0, ((fibHomCov W g).d i j (a, b)).2)
      have hd : (fibHomCov W g).d i j = AddCommGrpCat.ofHom (fibHomCovD W g i j hij) := dite_eq_left hij
      refine Prod.ext ?_ (Prod.ext (addCommGrp_eq_zero_of_isZero (isZero_zero _) _) ?_)
      · rw [fiberComplex_d_apply _ _ i j hij, hd]
        rfl
      · rw [fiberComplex_d_apply_snd_snd _ _ i j hij, homComplex_XIsoOfEq_hom_apply, hd]
        show cochainRegrade W V _ (a.comp (Cochain.ofHom g) (add_zero i) - (0 : Cochain W V i)) - δ (i - 1) (j - 1) b =
          cochainRegrade W V _ (a.comp (Cochain.ofHom g) (add_zero i) - δ (i - 1) i b)
        rw [sub_zero, cochainRegrade_sub, cochainRegrade_δ])

variable (W) in
omit [HasBinaryBiproducts C] in
theorem fibHomCovIsoFiberComplex_hom_fiberFst :
    (fibHomCovIsoFiberComplex W g).hom ≫ fiberFst _ _ = fibHomCovFst W g := rfl

variable (W) in
/-- The cochain map `Hom(W, Fib g) ⟶ Q(Hom(W, V))` into the path object. -/
def homCoconeToPath : HomComplex W (mappingCocone g) ⟶ pathComplex (HomComplex W V) :=
  (homCoconeIso g).hom ≫ (fibHomCovIsoFiberComplex W g).hom ≫ fiberToPath _ _

/-- On `z` of degree `q`, the map into the path object is `(g_* fst_* z, 0, -snd_* z)`. -/
theorem homCoconeToPath_f_apply (q : ℤ) (z : Cochain W (mappingCocone g) q) :
    (homCoconeToPath W g).f q z =
      ((z.comp (Cochain.ofHom (mappingCocone.fst g)) (add_zero q)).comp (Cochain.ofHom g)
        (add_zero q), 0, -z.comp (mappingCocone.snd g) (show q + -1 = q - 1 by omega)) :=
  Prod.ext rfl (Prod.ext ((0 : HomologicalComplex.zero ⟶ HomComplex W V).f q).hom.map_zero rfl)

/-- `fst_* : Hom(W, Fib g) ⟶ Hom(W, U)` is surjective in every degree. -/
theorem homComplexPostcomp_fst_f_surjective (q : ℤ) :
    Function.Surjective ((homComplexPostcomp W (mappingCocone.fst g)).f q) := fun a ↦
  ⟨mappingCocone.liftCochain g a 0 (show q - 1 + 1 = q by omega), by
    change Cochain.comp _ (Cochain.ofHom (mappingCocone.fst g)) (add_zero q) = a
    simp⟩

/-- **The cocone projection is a Kan fibration.** `Γ T (fst_*) : Γ T Hom(W, Fib g) ⟶
Γ T Hom(W, U)` is a Kan fibration of the underlying simplicial sets. -/
theorem fibration_doldKanMap_homComplexPostcomp_fst :
    Fibration (Functor.whiskerRight (doldKanMap (homComplexPostcomp W (mappingCocone.fst g)))
      (forget AddCommGrpCat.{v})) :=
  fibration_Γ_map _ (truncLE'Map_f_succ_surjective _ fun _ ↦
    homComplexPostcomp_fst_f_surjective g _)

variable (W) in
/-- At the cochain level, `Hom(W, Fib g)` is the pullback of the endpoints of the path object of
`Hom(W, V)` along `(g_*, 0)`, with the actual projection `fst_*`. -/
theorem isPullback_homCocone :
    IsPullback (homCoconeToPath W g) (homComplexPostcomp W (mappingCocone.fst g))
      (DoldKanMappingFibers.pathEndpoints (HomComplex W V)) (prodComplexLift (homComplexPostcomp W g) 0) := by
  refine (isPullback_fiberComplex_zero (homComplexPostcomp W g)).of_iso
    (homCoconeIso g ≪≫ fibHomCovIsoFiberComplex W g).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ (by simp) (by simp)
  · simp [homCoconeToPath]
  · rw [← homCoconeIso_hom_fibHomCovFst, ← fibHomCovIsoFiberComplex_hom_fiberFst]
    simp

/-- **Covariant Dold–Kan homotopy fiber.** `Γ T Hom(W, Fib g)` is the pullback of the endpoint
fibration `Γ T Q(Hom(W, V)) ⟶ Γ T (Hom(W, V) × Hom(W, V))` along `Γ T (g_*, 0)`, with the actual
projection `Γ T (fst_*)` to `Γ T Hom(W, U)`: it is the homotopy fiber of `Γ T g_*` over the zero
vertex. -/
theorem isPullback_doldKanMap_homCocone :
    IsPullback
      (Functor.whiskerRight (doldKanMap (homCoconeToPath W g)) (forget AddCommGrpCat.{v}))
      (Functor.whiskerRight (doldKanMap (homComplexPostcomp W (mappingCocone.fst g)))
        (forget AddCommGrpCat.{v}))
      (Functor.whiskerRight (doldKanMap (DoldKanMappingFibers.pathEndpoints (HomComplex W V)))
        (forget AddCommGrpCat.{v}))
      (Functor.whiskerRight (doldKanMap (prodComplexLift (homComplexPostcomp W g) 0))
        (forget AddCommGrpCat.{v})) :=
  isPullback_doldKanMap (isPullback_homCocone W g)

end Covariant

end HigherToposTheory.DoldKanHomConeFibers
