module

public import HigherToposTheory.Chapter4.ConstantConeMappingSpace
public import HigherToposTheory.Chapter4.OppositeLimitDiagrams
public import HigherToposTheory.Chapter5.CylinderCompositionSquares
import all HigherToposTheory.Chapter4.ColimitMappingSpaceCriterion
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import all LeanFormalizations.Quasicategories.StandardCylinderPointJoin
import all HigherToposTheory.Chapter5.CylinderCompositionSquares
import HigherToposTheory.Chapter2.LeftMappingSpaces
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.PointedYonedaTransport

/-!
# Cones over constant diagrams and composition of mapping spaces

A cone over the constant diagram `K ⟶ C` with value `x` and with cone point `a` is a family of
edges `a ⟶ x` parametrized by `K`, that is, a map `K ⟶ Map(a, x)` (`limitConeFamily`). Composition
with the family gives for each object `y` a map `Map(y, a) ⟶ Map(y, x)^K`
(`spaceCotensorComparison`).
We show that the cone is a limit cone if and only if all these maps are equivalences
(`isLimitDiagram_iff_spaceCotensorComparison`).

The statement for colimit cones (`isColimitDiagram_iff_spaceTensorComparison`) is
[HTT Corollary 4.4.4.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=320), where the
comparison map of the cone (`constantConeMappingSpaceComposition`) is identified with the
composition of mapping spaces. The statement for limit cones follows by passing to the opposite
∞-category, since the composition of `C.op` is the opposite of the composition of `C`
(`cylinderPostcomposition_op`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open MonoidalClosed
open LeanFormalizations.Quasicategories hiding simplicialJoinInl simplicialJoinInr simplicialJoin
  rightMappingSpace
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {K C : SSet.{u}}

/-! ### The cylinder of a cone -/

/-- The collapse of the cylinder on `T` to the left cone, which sends the lower end to the cone
point. -/
private def leftConeCylinder (T : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ T ⟶ simplicialJoin Δ[0] T :=
  apexProbeCylinder T ≫ fatJoinCylinderComparison Δ[0] T

/-- The collapse of the cylinder on `T` to the right cone, which sends the upper end to the cone
point. -/
private def rightConeCylinder (T : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ T ⟶ simplicialJoin T Δ[0] :=
  (β_ (Δ[1] : SSet.{u}) T).hom ≫ coneEdgeShape T

private theorem leftConeCylinder_naturality {T U : SSet.{u}} (f : T ⟶ U) :
    Δ[1] ◁ f ≫ leftConeCylinder U =
      leftConeCylinder T ≫ simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) := by
  rw [leftConeCylinder, leftConeCylinder, Category.assoc, ← fatJoinCylinderComparison_naturality,
    ← Category.assoc, ← Category.assoc]
  congr 1

private theorem rightConeCylinder_naturality {T U : SSet.{u}} (f : T ⟶ U) :
    Δ[1] ◁ f ≫ rightConeCylinder U =
      rightConeCylinder T ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) := by
  rw [rightConeCylinder, rightConeCylinder, coneEdgeShape, coneEdgeShape]
  simp only [Category.assoc]
  rw [← fatJoinCylinderComparison_naturality]
  simp only [← Category.assoc]
  congr 1

private theorem comparison_stdSimplex {m p q : ℕ} (f : ⦋m⦌ ⟶ ⦋p⦌) (g : ⦋m⦌ ⟶ ⦋q⦌)
    (t : (Δ[1] : SSet.{u}) _⦋m⦌) :
    (fatJoinCylinderComparison Δ[p] Δ[q]).app (op ⦋m⦌)
        ((SSet.yonedaEquiv (SSet.stdSimplex.map f), SSet.yonedaEquiv (SSet.stdSimplex.map g)), t) =
      (cylinderToJoinBlocks f g).app _ (t, SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) := by
  rw [fatJoinCylinderComparison_app, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h := cylinderToJoinBlocks_postcomp.{u} (𝟙 ⦋m⦌) (𝟙 ⦋m⦌) f g
  rw [Category.id_comp, Category.id_comp] at h
  exact congrArg (fun k ↦ k.app _ (t, SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u})))) h

private theorem blocks_precomp {m n p q : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋n⦌ ⟶ ⦋p⦌) (b : ⦋n⦌ ⟶ ⦋q⦌)
    (t : (Δ[1] : SSet.{u}) _⦋m⦌) :
    (cylinderToJoinBlocks a b).app _ (t, SSet.yonedaEquiv (SSet.stdSimplex.map g)) =
      (cylinderToJoinBlocks (g ≫ a) (g ≫ b)).app _
        (t, SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) := by
  have h : SSet.yonedaEquiv (SSet.stdSimplex.map g) = (SSet.stdSimplex.map g).app _
      (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
  rw [← cylinderToJoinBlocks_precomp]
  exact congrArg (fun k ↦ (cylinderToJoinBlocks a b).app _ (t, k)) h

private theorem exists_yonedaEquiv_map {m n : ℕ} (y : (Δ[n] : SSet.{u}) _⦋m⦌) :
    ∃ g : ⦋m⦌ ⟶ ⦋n⦌, SSet.yonedaEquiv (SSet.stdSimplex.map g) = y :=
  ⟨SSet.stdSimplex.objEquiv y, by rw [SSet.yonedaEquiv_map, Equiv.symm_apply_apply]⟩

private theorem leftConeCylinder_stdSimplex (n : ℕ) :
    leftConeCylinder (Δ[n] : SSet.{u}) = cylinderToPrefixPointJoin n := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨t, y⟩
  obtain ⟨g, rfl⟩ := exists_yonedaEquiv_map y
  rw [cylinderToPrefixPointJoin]
  have h := blocks_precomp g (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (𝟙 _) t
  rw [Category.comp_id] at h
  exact (comparison_stdSimplex (g ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) g t).trans h.symm

private theorem rightConeCylinder_stdSimplex (n : ℕ) :
    rightConeCylinder (Δ[n] : SSet.{u}) = cylinderToSuffixPointJoin n := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨t, y⟩
  obtain ⟨g, rfl⟩ := exists_yonedaEquiv_map y
  rw [cylinderToSuffixPointJoin]
  have h := blocks_precomp g (𝟙 _) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) t
  rw [Category.comp_id] at h
  exact (comparison_stdSimplex g (g ≫ SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) t).trans h.symm

/-- Maps out of a cylinder are determined by the simplices of the parameter. -/
private theorem cylinder_hom_ext {T : SSet.{u}} {f g : (Δ[1] : SSet.{u}) ⊗ T ⟶ C}
    (h : ∀ (n : ℕ) (σ : (Δ[n] : SSet.{u}) ⟶ T), Δ[1] ◁ σ ≫ f = Δ[1] ◁ σ ≫ g) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨t, y⟩
  have hy : (SSet.yonedaEquiv.symm y).app _ (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) = y := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have := congrArg (fun k ↦ k.app _ (t, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))))
    (h n (SSet.yonedaEquiv.symm y))
  exact (congrArg (fun k ↦ f.app _ (t, k)) hy).symm.trans
    (this.trans (congrArg (fun k ↦ g.app _ (t, k)) hy))

/-- A family of points of the left mapping space, as a family of edges. -/
private theorem leftMappingSpaceToCylinderFiber_val {T : SSet.{u}} (x y : C _⦋0⦌)
    (f : T ⟶ leftMappingSpace x y) :
    (cylinderMappingFiberHomEquiv x y (f ≫ leftMappingSpaceToCylinderFiber x y)).val =
      leftConeCylinder T ≫ (leftMappingSpaceHomEquiv T x y f).val := by
  apply cylinder_hom_ext
  intro n σ
  rw [← cylinderMappingFiberHomEquiv_naturality, ← Category.assoc,
    leftMappingSpaceToCylinderFiber_computation, leftMappingSpaceHomEquiv_naturality,
    ← leftConeCylinder_stdSimplex]
  exact congrArg (· ≫ (leftMappingSpaceHomEquiv T x y f).val) (leftConeCylinder_naturality σ).symm

/-- A family of points of the right mapping space, as a family of edges. -/
private theorem rightMappingSpaceToCylinderFiber_val {T : SSet.{u}} (x y : C _⦋0⦌)
    (f : T ⟶ LeanFormalizations.Quasicategories.rightMappingSpace x y) :
    (cylinderMappingFiberHomEquiv x y (f ≫ rightMappingSpaceToCylinderFiber x y)).val =
      rightConeCylinder T ≫
        (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x y f).val := by
  apply cylinder_hom_ext
  intro n σ
  rw [← cylinderMappingFiberHomEquiv_naturality, ← Category.assoc,
    rightMappingSpaceToCylinderFiber_computation,
    LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv_naturality,
    ← rightConeCylinder_stdSimplex]
  exact congrArg (· ≫ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x y f).val)
    (rightConeCylinder_naturality σ).symm

/-! ### The family of edges of a cone -/

/-- The family of edges `a ⟶ x` parametrized by `K` which is given by a left cone with cone point
`a` over the constant diagram `K ⟶ C` with value `x`. -/
def limitConeFamily (q : simplicialLeftCone K ⟶ C) {a x : C _⦋0⦌}
    (ha : simplicialLeftConePoint.app K ≫ q = SSet.const a)
    (hx : simplicialLeftConeDiagram.app K ≫ q = SSet.const x) : K ⟶ cylinderMappingFiber a x :=
  (leftMappingSpaceHomEquiv K a x).symm ⟨q, ha, hx⟩ ≫ leftMappingSpaceToCylinderFiber a x

/-- Each family of edges `a ⟶ x` is the family of a cone, up to homotopy. -/
theorem exists_limitConeFamily_eq [C.Quasicategory] {a x : C _⦋0⦌}
    (l : K ⟶ cylinderMappingFiber a x) :
    ∃ (q : simplicialLeftCone K ⟶ C) (ha : simplicialLeftConePoint.app K ≫ q = SSet.const a)
      (hx : simplicialLeftConeDiagram.app K ≫ q = SSet.const x),
      toKanHomotopyCategory.map (limitConeFamily q ha hx) = toKanHomotopyCategory.map l := by
  have := cylinderMappingFiber_kanComplex a x
  obtain ⟨g, -, hg⟩ := hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber a x
  let f := leftMappingSpaceHomEquiv K a x (l ≫ g)
  have hf : limitConeFamily f.val f.property.1 f.property.2 =
      l ≫ g ≫ leftMappingSpaceToCylinderFiber a x :=
    (congrArg (· ≫ leftMappingSpaceToCylinderFiber a x)
      ((leftMappingSpaceHomEquiv K a x).symm_apply_apply (l ≫ g))).trans (Category.assoc _ _ _)
  refine ⟨f.val, f.property.1, f.property.2, ?_⟩
  rw [hf, Functor.map_comp, (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 hg,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The family of edges `x ⟶ a` parametrized by `K` which is given by a right cone with cone point
`a` over the constant diagram `K ⟶ C` with value `x`. -/
def colimitConeFamily (q : simplicialRightCone K ⟶ C) {a x : C _⦋0⦌}
    (hx : simplicialRightConeDiagram.app K ≫ q = SSet.const x)
    (ha : simplicialRightConePoint.app K ≫ q = SSet.const a) : K ⟶ cylinderMappingFiber x a :=
  (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv K x a).symm ⟨q, hx, ha⟩ ≫
    rightMappingSpaceToCylinderFiber x a

private theorem colimitConeFamily_val (q : simplicialRightCone K ⟶ C) {a x : C _⦋0⦌}
    (hx : simplicialRightConeDiagram.app K ≫ q = SSet.const x)
    (ha : simplicialRightConePoint.app K ≫ q = SSet.const a) :
    (cylinderMappingFiberHomEquiv x a (colimitConeFamily q hx ha)).val =
      rightConeCylinder K ≫ q := by
  rw [colimitConeFamily, rightMappingSpaceToCylinderFiber_val, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem pointFiber_val (x y : C _⦋0⦌) {n : ℕ}
    (f : Δ[n] ⟶ simplicialUndercategoryFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
      (SSet.const y)) :
    (leftMappingSpaceHomEquiv Δ[n] x y
        (f ≫ (simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).hom)).val =
      thinConeProbe (SSet.const x) y f := by
  rw [leftMappingSpaceHomEquiv_standard_val, Category.assoc,
    simplicialUndercategoryPointFiberIsoLeftMappingSpace_fst, ← Category.assoc, thinConeProbe,
    simplicialUndercategoryHomEquiv_stdSimplex_right, SSet.yonedaEquiv_comp]
  exact simplicialUndercategoryIsoShared_hom_app_right (SSet.const x) _ _

private theorem thinConeProbe_naturality (p : K ⟶ C) (y : C _⦋0⦌) {S T : SSet.{u}} (σ : S ⟶ T)
    (f : T ⟶ simplicialUndercategoryFiber p (SSet.const y)) :
    thinConeProbe p y (σ ≫ f) = simplicialJoinBifunctor.map (𝟙 K ×ₘ σ) ≫ thinConeProbe p y f := by
  rw [thinConeProbe, Category.assoc, simplicialUndercategoryHomEquiv_naturality]

private theorem thinConeProbe_cast {p : (Δ[0] : SSet.{u}) ⟶ C} (x y : C _⦋0⦌)
    (h : p = SSet.const x) {T : SSet.{u}} (f : T ⟶ leftMappingSpace x y) :
    leftConeCylinder T ≫ thinConeProbe p y (f ≫ (eqToIso (congrArg
      (fun v ↦ simplicialUndercategoryFiber v (SSet.const y)) h) ≪≫
        simplicialUndercategoryPointFiberIsoLeftMappingSpace x y).inv) =
      leftConeCylinder T ≫ (leftMappingSpaceHomEquiv T x y f).val := by
  subst h
  apply cylinder_hom_ext
  intro n σ
  rw [← leftMappingSpaceToCylinderFiber_val, ← cylinderMappingFiberHomEquiv_naturality,
    ← Category.assoc σ, leftMappingSpaceToCylinderFiber_val, ← Category.assoc,
    leftConeCylinder_naturality, Category.assoc, ← thinConeProbe_naturality, ← pointFiber_val]
  simp

private theorem colimitConeApexMappingCylinder_eq (q : simplicialJoin K Δ[0] ⟶ C) (y : C _⦋0⦌)
    {T : SSet.{u}} (f : T ⟶ leftMappingSpace (colimitConeApex q) y) :
    colimitConeApexMappingCylinder q y f = (cylinderMappingFiberHomEquiv _ y
      (f ≫ leftMappingSpaceToCylinderFiber (colimitConeApex q) y)).val := by
  rw [leftMappingSpaceToCylinderFiber_val]
  exact (Category.assoc _ _ _).symm.trans (thinConeProbe_cast _ y (colimitConeApex_const q).symm f)

/-! ### The comparison map of a colimit cone -/

/-- **The comparison map of a colimit cone is composition with its family of edges.** This holds
for each family of maps out of the cone point. -/
private theorem uncurry_constantConeMappingSpaceComposition [C.Quasicategory]
    (q : simplicialJoin K Δ[0] ⟶ C) {x : C _⦋0⦌} (hx : colimitConeDiagram q = SSet.const x)
    (z : C _⦋0⦌) {T : SSet.{u}} (f : T ⟶ leftMappingSpace (colimitConeApex q) z) :
    toKanHomotopyCategory.map (uncurry (f ≫ constantConeMappingSpaceComposition q hx z)) =
      toKanHomotopyCategory.map (lift
        (fst K T ≫ colimitConeFamily q hx (colimitConeApex_const q).symm)
        (snd K T ≫ f ≫ leftMappingSpaceToCylinderFiber (colimitConeApex q) z) ≫
          cylinderPostcomposition x (colimitConeApex q) z) := by
  obtain ⟨w, h₀, h₁, hs, hl⟩ := exists_constantConeMappingSpaceCompositionWitness q hx z f
  let s : (Δ[1] : SSet.{u}) ⊗ ((K ⊗ T) ⊗ Δ[1]) ⟶ K ⊗ ((Δ[1] ⊗ T) ⊗ Δ[1]) :=
    lift (snd _ _ ≫ fst _ _ ≫ fst _ _)
      (lift (lift (fst _ _) (snd _ _ ≫ fst _ _ ≫ snd _ _)) (snd _ _ ≫ snd _ _))
  let G : (Δ[1] : SSet.{u}) ⊗ ((K ⊗ T) ⊗ Δ[1]) ⟶ C :=
    s ≫ uncurry (fatJoinCylinder Δ[1] T ≫ w)
  have hr (i : Fin 2) : (leftCylinderEndpoint i ((K ⊗ T) ⊗ Δ[1]) ≫ s) ≫
      uncurry (fatJoinCylinder Δ[1] T ≫ w) = ((β_ (K ⊗ T) (Δ[1] : SSet.{u})).hom ≫
        (constantDiagramCylinderReorder K T).hom) ≫ uncurry (fatEdgeCylinder i T ≫ w) := by
    have h : leftCylinderEndpoint i ((K ⊗ T) ⊗ Δ[1]) ≫ s =
        ((β_ (K ⊗ T) (Δ[1] : SSet.{u})).hom ≫ (constantDiagramCylinderReorder K T).hom) ≫
          K ◁ lift (lift (SSet.const (endpointVertex i)) (snd Δ[1] T)) (fst Δ[1] T) := rfl
    rw [h, Category.assoc, ← uncurry_natural_left, ← Category.assoc _ (fatJoinCylinder _ _)]
    rfl
  have h := cylinderPostcomposition_square G
    (fst K T ≫ colimitConeFamily q hx (colimitConeApex_const q).symm)
    (snd K T ≫ f ≫ leftMappingSpaceToCylinderFiber (colimitConeApex q) z)
    (uncurry (f ≫ constantConeMappingSpaceComposition q hx z)) (constantCylinder (K ⊗ T) z)
    ?_ ?_ ?_ ?_
  · rw [cylinderPostcomposition_constant] at h
    exact h.symm
  · have hr : Δ[1] ◁ SSet.ι₀ ≫ s = lift (snd _ _ ≫ fst _ _)
        (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ K ◁ SSet.ι₀ := rfl
    have hr' : lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫
        K ◁ fst (Δ[1] : SSet.{u}) T = Δ[1] ◁ fst K T ≫ (β_ (Δ[1] : SSet.{u}) K).hom := rfl
    have hc : (cylinderMappingFiberHomEquiv x (colimitConeApex q)
        (colimitConeFamily q hx (colimitConeApex_const q).symm)).val =
          ((β_ (Δ[1] : SSet.{u}) K).hom ≫ coneEdgeShape K) ≫ q := colimitConeFamily_val _ _ _
    rw [cylinderMappingFiberHomEquiv_naturality, hc, ← Category.assoc, hr, Category.assoc,
      ← uncurry_natural_left, ← Category.assoc SSet.ι₀, ι₀_fatJoinCylinder, Category.assoc, h₀,
      uncurry_natural_left, ← Category.assoc, hr', colimitConeNaturalTransformation, uncurry_curry]
    simp only [Category.assoc]
  · rw [← Category.assoc, hr 1, hs, uncurry_curry, colimitConeApexMappingCylinder_eq,
      cylinderFamilyPrism, cylinderMappingFiberHomEquiv_naturality _ _ (snd K T), Category.assoc]
    rfl
  · rw [← Category.assoc, hr 0, cylinderFamilyPrism, hl, Category.assoc]
  · have hr : Δ[1] ◁ SSet.ι₁ ≫ s = lift (snd _ _ ≫ fst _ _)
        (lift (fst _ _) (snd _ _ ≫ snd _ _)) ≫ K ◁ SSet.ι₁ := rfl
    rw [← Category.assoc, hr, Category.assoc, ← uncurry_natural_left, ← Category.assoc SSet.ι₁,
      ι₁_fatJoinCylinder, Category.assoc, h₁, uncurry_natural_left,
      const_functionSpaceVertexEquiv_uncurry, SSet.comp_const, SSet.comp_const, SSet.comp_const,
      constantCylinder_val]

/-! ### Comparison maps -/

/-- Composition with a family of edges `a ⟶ x` parametrized by `K`, as a map from the mapping space
`Map(y, a)` to the space of maps from `K` to `Map(y, x)`. -/
@[expose] def spaceCotensorComparison [C.Quasicategory] {a x : C _⦋0⦌}
    (l : K ⟶ cylinderMappingFiber a x) (y : C _⦋0⦌) :
    cylinderMappingFiber y a ⟶ (ihom K).obj (cylinderMappingFiber y x) :=
  curry (lift (snd K _) (fst K _ ≫ l) ≫ cylinderPostcomposition y a x)

/-- Composition with a family of edges `x ⟶ a` parametrized by `K`, as a map from the mapping space
`Map(a, y)` to the space of maps from `K` to `Map(x, y)`. -/
@[expose] def spaceTensorComparison [C.Quasicategory] {a x : C _⦋0⦌}
    (l : K ⟶ cylinderMappingFiber x a) (y : C _⦋0⦌) :
    cylinderMappingFiber a y ⟶ (ihom K).obj (cylinderMappingFiber x y) :=
  curry (lift (fst K _ ≫ l) (snd K _) ≫ cylinderPostcomposition x a y)

/-- Equality in the homotopy category of spaces of maps to a function space can be checked on the
adjoint maps. -/
theorem toKanHomotopyCategory_map_curry_iff {T M : SSet.{u}} [M.KanComplex] {f g : K ⊗ T ⟶ M} :
    toKanHomotopyCategory.map (curry f) = toKanHomotopyCategory.map (curry g) ↔
      toKanHomotopyCategory.map f = toKanHomotopyCategory.map g := by
  constructor
  · intro h
    have hc (k : K ⊗ T ⟶ M) : lift (fst K T) (snd K T ≫ curry k) ≫ (ihom.ev K).app M = k := by
      have hl : lift (fst K T) (snd K T ≫ curry k) = K ◁ curry k := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hl, ← uncurry_eq, uncurry_curry]
    have h' := geometric_lift_congr_right (fst K T) (toKan_map_eq_iff_geometric.1
      (show toKanHomotopyCategory.map (snd K T ≫ curry f) =
        toKanHomotopyCategory.map (snd K T ≫ curry g) by
          rw [Functor.map_comp, h, ← Functor.map_comp])) ((ihom.ev K).app M)
    rw [hc, hc] at h'
    exact toKan_map_eq_iff_geometric.2 h'
  · intro h
    obtain ⟨H⟩ := (toKanHomotopyCategory_map_eq_iff_homotopy _ _).1 h
    exact (toKanHomotopyCategory_map_eq_iff_homotopy _ _).2 ⟨curryHomotopy H⟩

/-- **A right cone over a constant diagram is a colimit cone if and only if composition with its
family of edges is an equivalence on mapping spaces.** -/
theorem isColimitDiagram_iff_spaceTensorComparison [C.Quasicategory] (q : simplicialRightCone K ⟶ C)
    {a x : C _⦋0⦌} (hx : simplicialRightConeDiagram.app K ≫ q = SSet.const x)
    (ha : simplicialRightConePoint.app K ≫ q = SSet.const a) :
    IsColimitDiagram q ↔ ∀ y : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (spaceTensorComparison (colimitConeFamily q hx ha) y)) := by
  obtain rfl : colimitConeApex q = a := by
    have h := congrArg SSet.yonedaEquiv ha
    rwa [SSet.yonedaEquiv_const] at h
  refine (isColimitDiagram_iff_constantConeMappingSpaceComposition q hx).trans
    (forall_congr' fun y ↦ ?_)
  have := cylinderMappingFiber_kanComplex x y
  have := cylinderMappingFiber_kanComplex (colimitConeApex q) y
  have := leftMappingSpace_kanComplex (colimitConeApex q) y
  have h := toKanHomotopyCategory_map_curry_iff.2
    (uncurry_constantConeMappingSpaceComposition q hx y (𝟙 _))
  have h' : curry (lift (fst K _ ≫ colimitConeFamily q hx (colimitConeApex_const q).symm)
      (snd K _ ≫ 𝟙 _ ≫ leftMappingSpaceToCylinderFiber (colimitConeApex q) y) ≫
        cylinderPostcomposition x (colimitConeApex q) y) =
      leftMappingSpaceToCylinderFiber (colimitConeApex q) y ≫
        spaceTensorComparison (colimitConeFamily q hx ha) y := by
    rw [spaceTensorComparison, ← curry_natural_left]
    congr 1
  have : IsIso (toKanHomotopyCategory.map
      (leftMappingSpaceToCylinderFiber (colimitConeApex q) y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _)
  have h₂ := (congrArg toKanHomotopyCategory.map ((curry_uncurry _).trans (Category.id_comp _)))
    |>.symm.trans (h.trans ((congrArg _ h').trans (Functor.map_comp _ _ _)))
  rw [h₂, isIso_comp_left_iff]

/-! ### Opposites -/

section Opposite

private instance : (opFunctor.{u}).IsEquivalence := opEquivalence.isEquivalence_functor
private instance : PreservesLimits opFunctor.{u} :=
  opEquivalence.toAdjunction.rightAdjoint_preservesLimits
private instance : MonoidalClosedFunctor opFunctor.{u} :=
  cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts opFunctor opEquivalence.toAdjunction

/-- The comparison map in the opposite ∞-category. -/
private theorem opposite_spaceCotensorComparison [C.Quasicategory] [C.op.Quasicategory]
    {a x : C _⦋0⦌} (l : K ⟶ cylinderMappingFiber a x) (y : C _⦋0⦌) :
    toKanHomotopyCategory.map (opFunctor.map (spaceCotensorComparison l y) ≫
        (expComparison opFunctor K).app _ ≫ (ihom K.op).map (cylinderMappingFiberOpIso y x).hom) =
      toKanHomotopyCategory.map ((cylinderMappingFiberOpIso y a).hom ≫
        spaceTensorComparison (oppositeCylinderFamily l) (opObjEquiv.symm y)) := by
  have := cylinderMappingFiber_kanComplex (opObjEquiv.symm x) (opObjEquiv.symm y)
  let D := cylinderMappingFiber y a
  let μ : K.op ⊗ D.op ⟶ (K ⊗ D).op := inv (CartesianMonoidalCategory.prodComparison opFunctor K D)
  have hf : μ ≫ opFunctor.map (fst K D) = fst K.op D.op :=
    (IsIso.inv_comp_eq _).2 (CartesianMonoidalCategory.prodComparison_fst opFunctor K D).symm
  have hs : μ ≫ opFunctor.map (snd K D) = snd K.op D.op :=
    (IsIso.inv_comp_eq _).2 (CartesianMonoidalCategory.prodComparison_snd opFunctor K D).symm
  have h₁ : opFunctor.map (spaceCotensorComparison l y) ≫ (expComparison opFunctor K).app _ ≫
      (ihom K.op).map (cylinderMappingFiberOpIso y x).hom =
        curry (μ ≫ oppositeCylinderFamily
          (lift (snd K D) (fst K D ≫ l) ≫ cylinderPostcomposition y a x)) := by
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, uncurry_natural_right]
    erw [uncurry_expComparison]
    rw [Category.assoc, ← CartesianMonoidalCategory.prodComparison_inv_natural_whiskerLeft_assoc,
      ← Functor.map_comp_assoc, ← uncurry_eq, spaceCotensorComparison, uncurry_curry]
    rfl
  have h₂ : (cylinderMappingFiberOpIso y a).hom ≫
      spaceTensorComparison (oppositeCylinderFamily l) (opObjEquiv.symm y) =
        curry (μ ≫ lift (oppositeCylinderFamily (fst K D ≫ l)) (oppositeCylinderFamily (snd K D)) ≫
          cylinderPostcomposition _ _ _) := by
    rw [spaceTensorComparison, ← curry_natural_left, ← Category.assoc, ← Category.assoc μ]
    congr 2
    apply CartesianMonoidalCategory.hom_ext
    · rw [oppositeCylinderFamily, oppositeCylinderFamily, Functor.map_comp]
      simp [reassoc_of% hf]
      rfl
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd, oppositeCylinderFamily]
      rw [reassoc_of% hs]
  rw [h₁, h₂]
  apply toKanHomotopyCategory_map_curry_iff.2
  rw [Functor.map_comp, cylinderPostcomposition_op, ← Functor.map_comp]

theorem isIso_spaceCotensorComparison_iff_opposite [C.Quasicategory] [C.op.Quasicategory]
    {a x : C _⦋0⦌} (l : K ⟶ cylinderMappingFiber a x) (y : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (spaceCotensorComparison l y)) ↔
      IsIso (toKanHomotopyCategory.map
        (spaceTensorComparison (oppositeCylinderFamily l) (opObjEquiv.symm y))) := by
  have h := opposite_spaceCotensorComparison l y
  rw [Functor.map_comp, Functor.map_comp toKanHomotopyCategory (cylinderMappingFiberOpIso y a).hom]
    at h
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (cylinderMappingFiberOpIso y a).hom), ← h,
    isIso_comp_right_iff, ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    ← simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    simplicialGeometricWeakEquivalences_opFunctor_map_iff]

end Opposite

theorem oppositeLimitConeDiagram_diagram_const (q : simplicialLeftCone K ⟶ C) {x : C _⦋0⦌}
    (hx : simplicialLeftConeDiagram.app K ≫ q = SSet.const x) :
    simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q =
      SSet.const (opObjEquiv.symm x) := by
  rw [oppositeLimitConeDiagram, simplicialLeftConeOpIso_inv_diagram_assoc, ← Functor.map_comp, hx,
    op_const]

theorem oppositeLimitConeDiagram_point_const (q : simplicialLeftCone K ⟶ C) {a : C _⦋0⦌}
    (ha : simplicialLeftConePoint.app K ≫ q = SSet.const a) :
    simplicialRightConePoint.app K.op ≫ oppositeLimitConeDiagram q =
      SSet.const (opObjEquiv.symm a) := by
  have h : simplicialRightConePoint.app K.op ≫ (simplicialLeftConeOpIso K).inv =
      (SSet.stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (simplicialLeftConePoint.app K) :=
    joinReverse_hom_inr K
  rw [oppositeLimitConeDiagram, ← Category.assoc, h, Category.assoc, ← Functor.map_comp, ha]
  exact (Iso.inv_comp_eq _).2 (opFunctor_map_const_vertex a)

/-- The family of edges of a left cone and the family of edges of its opposite cone agree. -/
theorem oppositeCylinderFamily_limitConeFamily (q : simplicialLeftCone K ⟶ C) {a x : C _⦋0⦌}
    (ha : simplicialLeftConePoint.app K ≫ q = SSet.const a)
    (hx : simplicialLeftConeDiagram.app K ≫ q = SSet.const x) :
    oppositeCylinderFamily (limitConeFamily q ha hx) =
      colimitConeFamily (oppositeLimitConeDiagram q) (oppositeLimitConeDiagram_diagram_const q hx)
        (oppositeLimitConeDiagram_point_const q ha) := by
  let f := (leftMappingSpaceHomEquiv K a x).symm ⟨q, ha, hx⟩
  have h₁ (b : K ⟶ cylinderMappingFiber a x) :
      oppositeCylinderFamily b = opFunctor.map b ≫ oppositeCylinderHom a x := by
    rw [oppositeCylinderHom_comp]
    apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    rw [oppositeCylinderFamily_val, oppositeCylinderTests_computation]
  have h₂ : oppositeJoinTests a x f =
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv K.op _ _).symm
        ⟨oppositeLimitConeDiagram q, oppositeLimitConeDiagram_diagram_const q hx,
          oppositeLimitConeDiagram_point_const q ha⟩ := by
    apply (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv K.op _ _).injective
    apply Subtype.ext
    rw [oppositeJoinTests_computation, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [h₁, limitConeFamily, Functor.map_comp, Category.assoc, opposite_actual_mappingComparison,
    ← Category.assoc, oppositeJoinHom_comp, h₂]
  rfl

/-- **A left cone over a constant diagram is a limit cone if and only if composition with its
family of edges is an equivalence on mapping spaces.** -/
theorem isLimitDiagram_iff_spaceCotensorComparison [C.Quasicategory] (q : simplicialLeftCone K ⟶ C)
    {a x : C _⦋0⦌} (ha : simplicialLeftConePoint.app K ≫ q = SSet.const a)
    (hx : simplicialLeftConeDiagram.app K ≫ q = SSet.const x) :
    IsLimitDiagram q ↔ ∀ y : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (spaceCotensorComparison (limitConeFamily q ha hx) y)) := by
  have : C.op.Quasicategory := quasicategory_op
  rw [isLimitDiagram_iff_isColimitDiagram_opposite,
    isColimitDiagram_iff_spaceTensorComparison _ (oppositeLimitConeDiagram_diagram_const q hx)
      (oppositeLimitConeDiagram_point_const q ha), ← oppositeCylinderFamily_limitConeFamily q ha hx]
  exact ⟨fun h y ↦ (isIso_spaceCotensorComparison_iff_opposite _ y).2 (h _),
    fun h y ↦ (isIso_spaceCotensorComparison_iff_opposite _ (opObjEquiv y)).1 (h _)⟩

end

end HigherToposTheory
