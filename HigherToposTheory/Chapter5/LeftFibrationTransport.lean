module

public import HigherToposTheory.Chapter5.SpaceTensorEnrichedComparison
import all HigherToposTheory.Chapter5.SpaceTensorEnrichedComparison

/-!
# Transport between the fibres of a left fibration

For a left fibration `q : E ⟶ C`, a family of points in the fibre over `y` and a family of
edges from `y` to `z` have a lift, whose terminal endpoint is a family of points in the fibre
over `z`. The endpoint is unique up to homotopy, so the mapping spaces of `C` act on the fibres
of `q` in the homotopy category of spaces. The action is compatible with composition and with
maps of left fibrations over `C`. It is the functor `hC ⟶ H` that corresponds to `q` in
[HTT Notation 4.4.4.8, p. 301](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=319).

`VertexFibreTransport` generalizes `CylinderTargetLift` (`SpaceTensorEnrichedComparison`) from
the fibration of arrows with a fixed source to all left fibrations. The composition square in
`VertexFibreTransport.exists_comp` still uses `CylinderTargetLift`. A later refactoring can
derive `CylinderTargetLift` and its lemmas from the general case.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HomotopicalAlgebra SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "Q" => toSimplicialGeometricHomotopyCategory

variable {B C D E E' : SSet.{u}} {x y z w : C _⦋0⦌}

/-- The fibre of a simplicial map over a vertex. -/
abbrev vertexFibre (q : E ⟶ C) (y : C _⦋0⦌) : SSet.{u} :=
  pullback q (SSet.const y : Δ[0] ⟶ C)

/-- The inclusion of the fibre over a vertex. -/
abbrev vertexFibreInclusion (q : E ⟶ C) (y : C _⦋0⦌) : vertexFibre q y ⟶ E :=
  pullback.fst q (SSet.const y : Δ[0] ⟶ C)

theorem vertexFibreInclusion_comp (q : E ⟶ C) (y : C _⦋0⦌) :
    vertexFibreInclusion q y ≫ q = SSet.const y := by
  rw [pullback.condition, SSet.comp_const]

/-- A family of points over `y` is a family of points of a fibre. -/
def vertexFibreLift (q : E ⟶ C) (f : B ⟶ E) (hf : f ≫ q = SSet.const y) : B ⟶ vertexFibre q y :=
  pullback.lift f (stdSimplex.isTerminalObj₀.from B) (by rw [hf, SSet.comp_const])

@[reassoc (attr := simp)]
theorem vertexFibreLift_inclusion (q : E ⟶ C) (f : B ⟶ E) (hf : f ≫ q = SSet.const y) :
    vertexFibreLift q f hf ≫ vertexFibreInclusion q y = f :=
  pullback.lift_fst _ _ _

theorem vertexFibre_hom_ext {q : E ⟶ C} {f g : B ⟶ vertexFibre q y}
    (h : f ≫ vertexFibreInclusion q y = g ≫ vertexFibreInclusion q y) : f = g :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The fibres of a left fibration are Kan complexes. -/
theorem kanComplex_vertexFibre {q : E ⟶ C} (hq : leftFibrations q) (y : C _⦋0⦌) :
    (vertexFibre q y).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex :=
    (kanComplex_iff_hornFilling _).2
      (fun _ _ f ↦ ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
  have h : IsLeftFibration (pullback.snd q (SSet.const y : Δ[0] ⟶ C)) :=
    (isLeftFibration_iff_leftFibrations _).2
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback q _) hq)
  let : Fibration (pullback.snd q (SSet.const y : Δ[0] ⟶ C)) :=
    fibration_of_isLeftFibration_of_kanComplex _ h
  exact isFibrant_of_fibration (pullback.snd q (SSet.const y : Δ[0] ⟶ C))

/-- The map of fibres given by a map over the base. -/
def vertexFibreMap {q : E ⟶ C} {q' : E' ⟶ C} (g : E ⟶ E') (hg : g ≫ q' = q) (y : C _⦋0⦌) :
    vertexFibre q y ⟶ vertexFibre q' y :=
  vertexFibreLift q' (vertexFibreInclusion q y ≫ g)
    (by rw [Category.assoc, hg, vertexFibreInclusion_comp])

@[reassoc (attr := simp)]
theorem vertexFibreMap_inclusion {q : E ⟶ C} {q' : E' ⟶ C} (g : E ⟶ E') (hg : g ≫ q' = q)
    (y : C _⦋0⦌) :
    vertexFibreMap g hg y ≫ vertexFibreInclusion q' y = vertexFibreInclusion q y ≫ g :=
  pullback.lift_fst _ _ _

/-- An isomorphism over the base restricts to an isomorphism of fibres. -/
@[expose, simps] def vertexFibreMapIso {q : E ⟶ C} {q' : E' ⟶ C} (e : E ≅ E')
    (he : e.hom ≫ q' = q) (y : C _⦋0⦌) : vertexFibre q y ≅ vertexFibre q' y where
  hom := vertexFibreMap e.hom he y
  inv := vertexFibreMap e.inv (by rw [← he, Iso.inv_hom_id_assoc]) y
  hom_inv_id := by
    apply vertexFibre_hom_ext
    rw [Category.assoc, vertexFibreMap_inclusion, vertexFibreMap_inclusion_assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply vertexFibre_hom_ext
    rw [Category.assoc, vertexFibreMap_inclusion, vertexFibreMap_inclusion_assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

/-- A lift of a family of edges from `y` to `z` with prescribed sources over `y`. -/
structure VertexFibreTransport (q : E ⟶ C) (a : B ⟶ vertexFibre q y)
    (b : B ⟶ cylinderMappingFiber y z) where
  /-- The lifted family of edges. -/
  lift : B ⊗ Δ[1] ⟶ E
  /-- The family lies over the given edges. -/
  target : lift ≫ q = cylinderFamilyPrism b
  /-- The family starts at the given points. -/
  source : SSet.ι₀ ≫ lift = a ≫ vertexFibreInclusion q y

namespace VertexFibreTransport

variable {q : E ⟶ C} {q' : E' ⟶ C} {a : B ⟶ vertexFibre q y} {b : B ⟶ cylinderMappingFiber y z}

/-- The terminal endpoint of a lifted family. -/
def result (l : VertexFibreTransport q a b) : B ⟶ vertexFibre q z :=
  vertexFibreLift q (SSet.ι₁ ≫ l.lift) (by rw [Category.assoc, l.target, cylinderFamilyPrism_one])

@[reassoc (attr := simp)]
theorem result_inclusion (l : VertexFibreTransport q a b) :
    l.result ≫ vertexFibreInclusion q z = SSet.ι₁ ≫ l.lift :=
  pullback.lift_fst _ _ _

/-- Lifts exist along a left fibration. -/
theorem nonempty (hq : leftFibrations q) (a : B ⟶ vertexFibre q y)
    (b : B ⟶ cylinderMappingFiber y z) : Nonempty (VertexFibreTransport q a b) := by
  let sq : CommSq (a ≫ vertexFibreInclusion q y) SSet.ι₀ q (cylinderFamilyPrism b) :=
    ⟨by rw [Category.assoc, vertexFibreInclusion_comp, SSet.comp_const, cylinderFamilyPrism_zero]⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint B q hq).sq_hasLift sq).exists_lift
  exact ⟨⟨l.l, l.fac_right, l.fac_left⟩⟩

/-- The endpoint does not depend on the lift, up to homotopy. -/
theorem result_homotopy (hq : leftFibrations q) (l m : VertexFibreTransport q a b) :
    Nonempty (SSet.Homotopy l.result m.result) := by
  let : (vertexFibre q z).KanComplex := kanComplex_vertexFibre hq z
  let d := cylinderFamilyPrism b
  let r : pullback (SSet.ι₁ ≫ d) q ⟶ vertexFibre q z :=
    vertexFibreLift q (pullback.snd (SSet.ι₁ ≫ d) q) (by
      rw [← pullback.condition]
      exact (congrArg (pullback.fst (SSet.ι₁ ≫ d) q ≫ ·)
        (cylinderFamilyPrism_one b)).trans (SSet.comp_const _ _))
  let H : SSet.Homotopy (SSet.ι₀ ≫ l.lift) (SSet.ι₀ ≫ m.lift) := {
    h := fst B Δ[1] ≫ (a ≫ vertexFibreInclusion q y)
    h₀ := by
      change SSet.ι₀ ≫ fst B Δ[1] ≫ a ≫ vertexFibreInclusion q y = SSet.ι₀ ≫ l.lift
      rw [SSet.ι₀_fst_assoc, l.source]
    h₁ := by
      change SSet.ι₁ ≫ fst B Δ[1] ≫ a ≫ vertexFibreInclusion q y = SSet.ι₀ ≫ m.lift
      rw [SSet.ι₁_fst_assoc, m.source]
    rel := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨e, _⟩
      exact e.property.elim }
  have hH : H.h ≫ q = fst B Δ[1] ≫ SSet.ι₀ ≫ d := by
    change (fst B Δ[1] ≫ a ≫ vertexFibreInclusion q y) ≫ q = _
    rw [Category.assoc, Category.assoc, vertexFibreInclusion_comp, cylinderFamilyPrism_zero,
      SSet.comp_const]
  have hr (n : VertexFibreTransport q a b) :
      endpointOfLift n.lift n.target SSet.ι₁ ≫ r = n.result := by
    apply vertexFibre_hom_ext
    rw [Category.assoc, vertexFibreLift_inclusion, result_inclusion, endpointOfLift,
      pullback.lift_snd]
  have h := endpointOfLift_homotopy hq l.target m.target H hH r
  rwa [hr, hr] at h

/-- Restrict a lift along a map of parameters. -/
def reindex {T : SSet.{u}} (l : VertexFibreTransport q a b) (k : T ⟶ B)
    {a' : T ⟶ vertexFibre q y} {b' : T ⟶ cylinderMappingFiber y z}
    (ha : k ≫ a = a') (hb : k ≫ b = b') : VertexFibreTransport q a' b' where
  lift := (k ▷ Δ[1]) ≫ l.lift
  target := by rw [Category.assoc, l.target, ← cylinderFamilyPrism_precomp, hb]
  source := by rw [SSet.ι₀_comp_assoc, l.source, ← Category.assoc k, ha]

theorem reindex_result {T : SSet.{u}} (l : VertexFibreTransport q a b) (k : T ⟶ B)
    {a' : T ⟶ vertexFibre q y} {b' : T ⟶ cylinderMappingFiber y z}
    (ha : k ≫ a = a') (hb : k ≫ b = b') : (l.reindex k ha hb).result = k ≫ l.result := by
  apply vertexFibre_hom_ext
  rw [result_inclusion, Category.assoc, result_inclusion]
  exact SSet.ι₁_comp_assoc _ _

/-- Apply a map over the base to a lift. -/
def map (l : VertexFibreTransport q a b) (g : E ⟶ E') (hg : g ≫ q' = q) :
    VertexFibreTransport q' (a ≫ vertexFibreMap g hg y) b where
  lift := l.lift ≫ g
  target := by rw [Category.assoc, hg, l.target]
  source := by rw [← Category.assoc, l.source, Category.assoc, Category.assoc,
    vertexFibreMap_inclusion]

theorem map_result (l : VertexFibreTransport q a b) (g : E ⟶ E') (hg : g ≫ q' = q) :
    (l.map g hg).result = l.result ≫ vertexFibreMap g hg z := by
  apply vertexFibre_hom_ext
  rw [result_inclusion, Category.assoc, vertexFibreMap_inclusion, result_inclusion_assoc]
  rfl

end VertexFibreTransport

/-- The family of constant edges at a vertex. -/
def constantCylinder (B : SSet.{u}) (y : C _⦋0⦌) : B ⟶ cylinderMappingFiber y y :=
  (cylinderMappingFiberHomEquiv y y).symm
    ⟨SSet.const y, by rw [SSet.comp_const], by rw [SSet.comp_const]⟩

theorem cylinderFamilyPrism_constantCylinder (B : SSet.{u}) (y : C _⦋0⦌) :
    cylinderFamilyPrism (constantCylinder B y) = SSet.const y := by
  rw [cylinderFamilyPrism, constantCylinder, Equiv.apply_symm_apply, SSet.comp_const]

theorem comp_constantCylinder {T : SSet.{u}} (k : T ⟶ B) (y : C _⦋0⦌) :
    k ≫ constantCylinder B y = constantCylinder T y := by
  apply (cylinderMappingFiberHomEquiv y y).injective
  apply Subtype.ext
  apply (cancel_epi (β_ T (Δ[1] : SSet.{u})).hom).1
  change cylinderFamilyPrism _ = cylinderFamilyPrism _
  rw [cylinderFamilyPrism_precomp, cylinderFamilyPrism_constantCylinder,
    cylinderFamilyPrism_constantCylinder, SSet.comp_const]

/-- Constant edges lift to constant edges. -/
def VertexFibreTransport.constant (q : E ⟶ C) (a : B ⟶ vertexFibre q y) :
    VertexFibreTransport q a (constantCylinder B y) where
  lift := fst B Δ[1] ≫ a ≫ vertexFibreInclusion q y
  target := by
    rw [Category.assoc, Category.assoc, vertexFibreInclusion_comp, SSet.comp_const,
      SSet.comp_const, cylinderFamilyPrism_constantCylinder]
  source := by rw [SSet.ι₀_fst_assoc]

theorem VertexFibreTransport.constant_result (q : E ⟶ C) (a : B ⟶ vertexFibre q y) :
    (constant q a).result = a := by
  apply vertexFibre_hom_ext
  rw [result_inclusion]
  change SSet.ι₁ ≫ fst B Δ[1] ≫ a ≫ vertexFibreInclusion q y = _
  rw [SSet.ι₁_fst_assoc]

/-- Transport along two families of edges is transport along the composite family. The square
of edges that defines the composite lifts to `E`, and its two ways around are the two lifts. -/
theorem VertexFibreTransport.exists_comp {q : E ⟶ C} (hq : leftFibrations q)
    (a : B ⟶ vertexFibre q y) (b : B ⟶ cylinderMappingFiber y z)
    (c : B ⟶ cylinderMappingFiber z w) (m : CylinderTargetLift b c) :
    ∃ (l : VertexFibreTransport q a b) (n : VertexFibreTransport q l.result c)
      (k : VertexFibreTransport q a m.result), n.result = k.result := by
  let P : (B ⊗ Δ[1]) ⊗ Δ[1] ⟶ C :=
    (β_ (B ⊗ Δ[1]) (Δ[1] : SSet.{u})).hom ≫ (fixedSourceArrowsHomEquiv y m.lift).val
  have hP₀ : SSet.ι₀ ≫ P = SSet.const y := by
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint]
    exact (fixedSourceArrowsHomEquiv y m.lift).property
  have hP₁ : SSet.ι₁ ≫ P = cylinderFamilyPrism c := by
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, fixedSourceArrowsHomEquiv_target,
      m.target]
  have hP (i : B ⟶ B ⊗ Δ[1]) (d : C _⦋0⦌) (f : B ⟶ cylinderMappingFiber y d)
      (hf : i ≫ m.lift = f ≫ cylinderToFixedSource y d) :
      (i ▷ Δ[1]) ≫ P = cylinderFamilyPrism f := by
    change (i ▷ Δ[1]) ≫ (β_ (B ⊗ Δ[1]) (Δ[1] : SSet.{u})).hom ≫ _ = _
    rw [BraidedCategory.braiding_naturality_left_assoc, ← fixedSourceArrowsHomEquiv_naturality,
      hf, cylinderToFixedSource_probe, cylinderFamilyPrism]
  let sq : CommSq (fst B Δ[1] ≫ a ≫ vertexFibreInclusion q y) SSet.ι₀ q P :=
    ⟨by rw [Category.assoc, Category.assoc, vertexFibreInclusion_comp, SSet.comp_const,
      SSet.comp_const, hP₀]⟩
  obtain ⟨M⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint (B ⊗ Δ[1]) q hq).sq_hasLift
    sq).exists_lift
  let l : VertexFibreTransport q a b :=
    { lift := (SSet.ι₀ ▷ Δ[1]) ≫ M.l
      target := by rw [Category.assoc, M.fac_right, hP _ _ b m.source]
      source := by rw [SSet.ι₀_comp_assoc, M.fac_left, SSet.ι₀_fst_assoc] }
  let k : VertexFibreTransport q a m.result :=
    { lift := (SSet.ι₁ ▷ Δ[1]) ≫ M.l
      target := by rw [Category.assoc, M.fac_right, hP _ _ _ m.result_fixedSource.symm]
      source := by rw [SSet.ι₀_comp_assoc, M.fac_left, SSet.ι₁_fst_assoc] }
  let n : VertexFibreTransport q l.result c :=
    { lift := SSet.ι₁ ≫ M.l
      target := by rw [Category.assoc, M.fac_right, hP₁]
      source := by rw [result_inclusion, SSet.ι₁_comp_assoc] }
  refine ⟨l, n, k, vertexFibre_hom_ext ?_⟩
  rw [result_inclusion, result_inclusion, SSet.ι₁_comp_assoc]

/-- The action of the mapping spaces of `C` on the fibres of a left fibration. -/
def vertexFibreTransport {q : E ⟶ C} (hq : leftFibrations q) (y z : C _⦋0⦌) :
    vertexFibre q y ⊗ cylinderMappingFiber y z ⟶ vertexFibre q z :=
  (VertexFibreTransport.nonempty hq (fst _ _) (snd _ _)).some.result

/-- Every lift computes the action in the homotopy category. -/
theorem VertexFibreTransport.result_class {q : E ⟶ C} (hq : leftFibrations q)
    {a : B ⟶ vertexFibre q y} {b : B ⟶ cylinderMappingFiber y z}
    (l : VertexFibreTransport q a b) :
    (Q).map l.result =
      (Q).map
        (CartesianMonoidalCategory.lift a b ≫ vertexFibreTransport hq y z) := by
  let : (vertexFibre q z).KanComplex := kanComplex_vertexFibre hq z
  let L := (VertexFibreTransport.nonempty hq
    (fst (vertexFibre q y) (cylinderMappingFiber y z)) (snd _ _)).some
  let M := L.reindex (CartesianMonoidalCategory.lift a b) (lift_fst _ _) (lift_snd _ _)
  have hm := L.reindex_result (CartesianMonoidalCategory.lift a b) (lift_fst a b) (lift_snd a b)
  change _ = (Q).map (CartesianMonoidalCategory.lift a b ≫ L.result)
  rw [← hm]
  exact (map_into_kan_eq_iff_homotopy_of_geometric_localization Q _ _).2 (l.result_homotopy hq M)

/-- Constant edges act trivially. -/
theorem vertexFibreTransport_constant {q : E ⟶ C} (hq : leftFibrations q)
    (a : B ⟶ vertexFibre q y) :
    (Q).map (CartesianMonoidalCategory.lift a (constantCylinder B y) ≫
      vertexFibreTransport hq y y) = (Q).map a := by
  rw [← (VertexFibreTransport.constant q a).result_class hq, VertexFibreTransport.constant_result]

/-- Tensoring with an object preserves equality in the homotopy category. -/
theorem geometric_map_whiskerRight {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : (Q).map f = (Q).map g) (Z : SSet.{u}) : (Q).map (f ▷ Z) = (Q).map (g ▷ Z) := by
  apply (cancel_epi (Functor.LaxMonoidal.μ Q X Z)).1
  rw [← Functor.LaxMonoidal.μ_natural_left, ← Functor.LaxMonoidal.μ_natural_left, h]

/-- The action is compatible with composition of edges. -/
theorem vertexFibreTransport_comp [C.Quasicategory] {q : E ⟶ C} (hq : leftFibrations q)
    (a : B ⟶ vertexFibre q y) (b : B ⟶ cylinderMappingFiber y z)
    (c : B ⟶ cylinderMappingFiber z w) :
    (Q).map (CartesianMonoidalCategory.lift a
        (CartesianMonoidalCategory.lift b c ≫ cylinderPostcomposition y z w) ≫
          vertexFibreTransport hq y w) =
      (Q).map (CartesianMonoidalCategory.lift
        (CartesianMonoidalCategory.lift a b ≫ vertexFibreTransport hq y z) c ≫
          vertexFibreTransport hq z w) := by
  let L := (CylinderTargetLift.nonempty
    (fst (cylinderMappingFiber y z) (cylinderMappingFiber z w)) (snd _ _)).some
  let M := L.reindex (CartesianMonoidalCategory.lift b c) (lift_fst _ _) (lift_snd _ _)
  have hM : M.result = CartesianMonoidalCategory.lift b c ≫ cylinderPostcomposition y z w :=
    L.reindex_result (CartesianMonoidalCategory.lift b c) (lift_fst b c) (lift_snd b c)
  obtain ⟨l, n, k, h⟩ := VertexFibreTransport.exists_comp hq a b c M
  have hl (f : B ⟶ vertexFibre q z) : CartesianMonoidalCategory.lift f c =
      CartesianMonoidalCategory.lift (𝟙 B) c ≫ f ▷ _ := by
    rw [lift_whiskerRight, Category.id_comp]
  rw [← hM, ← k.result_class hq, ← h, n.result_class hq, hl, hl, Category.assoc, Category.assoc,
    Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    geometric_map_whiskerRight (l.result_class hq)]

/-- The action is natural for maps of left fibrations. -/
theorem vertexFibreTransport_map {q : E ⟶ C} {q' : E' ⟶ C} (hq : leftFibrations q)
    (hq' : leftFibrations q') (g : E ⟶ E') (hg : g ≫ q' = q) (y z : C _⦋0⦌) :
    (Q).map (vertexFibreTransport hq y z ≫ vertexFibreMap g hg z) =
      (Q).map ((vertexFibreMap g hg y ▷ cylinderMappingFiber y z) ≫
        vertexFibreTransport hq' y z) := by
  let L := (VertexFibreTransport.nonempty hq
    (fst (vertexFibre q y) (cylinderMappingFiber y z)) (snd _ _)).some
  have h := (L.map g hg).result_class hq'
  rw [VertexFibreTransport.map_result] at h
  rw [show vertexFibreMap g hg y ▷ cylinderMappingFiber y z =
    CartesianMonoidalCategory.lift (fst _ _ ≫ vertexFibreMap g hg y) (snd _ _) by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerRight_fst]
    · rw [lift_snd, whiskerRight_snd]]
  exact h

end

end HigherToposTheory
