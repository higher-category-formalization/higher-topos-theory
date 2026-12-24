module

public import HigherToposTheory.Chapter6.LocalModelStructure.LocalEquivalences
public import HigherToposTheory.Chapter6.LocalModelStructure.SheafToposPoints
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter5.CompatibleKanFibrationReplacement
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import HigherToposTheory.Chapter6.LocalModelStructure.BooleanEquivalence
import LeanFormalizations.Quasicategories.FilteredColimitKanHomotopyEquivalences
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Local equivalences on stalks

[HTT Remark 6.5.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=684) (April 9, 2017,
printed p. 666). Let `(C, J)` be a small site whose topos of sheaves of sets has enough points. A
map `F ⟶ G` of simplicial presheaves on `C` is a local equivalence (`IsLocalEquivalence`, clause
`(W)` of HTT Proposition 6.5.2.1) iff `F_x ⟶ G_x` is a weak homotopy equivalence for every point
`x` of the topos.

* `isLocalEquivalence_iff_forall_simplicialStalk`: the printed statement.
* `isLocalEquivalence_iff_of_jointlyReflectIsomorphisms`: one conservative family of points of the
  topos suffices.
* `isLocalEquivalence_iff_of_isConservativeFamilyOfPoints`,
  `isLocalEquivalence_iff_forall_presheafFiber`: the same for the points of the site in Mathlib,
  where `F_x` is a filtered colimit of simplicial sets `F(X)`.
* `IsLocalEquivalence.presheafFiber_map`, `IsLocalEquivalence.simplicialStalk_map`: the direction
  that needs no condition on the points.

Weak homotopy equivalences of simplicial sets are `simplicialGeometricWeakEquivalences`: the maps
whose geometric realization is a weak homotopy equivalence.

**Proof.** Replace `F ⟶ G` by a sectionwise Kan fibration `p` between sectionwise Kan complexes.
This does not change whether the map is a local equivalence, and it changes the stalks by weak
homotopy equivalences, since stalks are filtered colimits. Now `p` is a local equivalence iff the
map from the presheaf of lifts of `∂Δ[n] ⟶ Δ[n]` to the presheaf of squares is locally surjective
for every `n`. This can be tested on stalks. Since `∂Δ[n]` and `Δ[n]` are finite, it says that every
`p_x` has the right lifting property for `∂Δ[n] ⟶ Δ[n]`.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.LocalModelStructure

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}

/-! ### Finite simplicial sets and stalks -/

section Germs

variable (Φ : GrothendieckTopology.Point.{u} J) {K : SSet.{u}} [IsFinitelyPresentable.{u} K]

/-- A map from a finitely presentable simplicial set to a stalk is defined on some neighborhood. -/
theorem exists_comp_toPresheafFiber_eq {F : Cᵒᵖ ⥤ SSet.{u}} (a : K ⟶ Φ.presheafFiber.obj F) :
    ∃ (X : C) (s : Φ.fiber.obj X) (b : K ⟶ F.obj (op X)), b ≫ Φ.toPresheafFiber X s F = a := by
  obtain ⟨j, b, hb⟩ :=
    IsFinitelyPresentable.exists_hom_of_isColimit (Φ.isColimitPresheafFiberCocone F) a
  exact ⟨j.unop.1, j.unop.2, b, hb⟩

/-- The neighborhood in `exists_comp_toPresheafFiber_eq` can be chosen over a given one. -/
theorem exists_comp_toPresheafFiber_eq_over {F : Cᵒᵖ ⥤ SSet.{u}} (a : K ⟶ Φ.presheafFiber.obj F)
    {X : C} (s : Φ.fiber.obj X) :
    ∃ (Y : C) (g : Y ⟶ X) (t : Φ.fiber.obj Y) (b : K ⟶ F.obj (op Y)),
      Φ.fiber.map g t = s ∧ b ≫ Φ.toPresheafFiber Y t F = a := by
  obtain ⟨Z, r, b, rfl⟩ := exists_comp_toPresheafFiber_eq Φ a
  obtain ⟨W, f, g, -⟩ :=
    IsCofilteredOrEmpty.cone_objs (Φ.fiber.elementsMk X s) (Φ.fiber.elementsMk Z r)
  refine ⟨W.1, f.1, W.2, b ≫ F.map g.1.op, f.2, ?_⟩
  rw [Category.assoc, Φ.toPresheafFiber_w]
  exact congrArg (fun r ↦ b ≫ Φ.toPresheafFiber Z r F) g.2

/-- Two maps from a finitely presentable simplicial set with the same germ agree on a smaller
neighborhood. -/
theorem exists_comp_map_eq_of_comp_toPresheafFiber_eq {F : Cᵒᵖ ⥤ SSet.{u}} {X : C}
    (s : Φ.fiber.obj X) {a b : K ⟶ F.obj (op X)}
    (h : a ≫ Φ.toPresheafFiber X s F = b ≫ Φ.toPresheafFiber X s F) :
    ∃ (Y : C) (g : Y ⟶ X) (t : Φ.fiber.obj Y),
      Φ.fiber.map g t = s ∧ a ≫ F.map g.op = b ≫ F.map g.op := by
  let j : Φ.fiber.Elementsᵒᵖ := op (Φ.fiber.elementsMk X s)
  obtain ⟨k, v, w, hvw⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    (Φ.isColimitPresheafFiberCocone F) (i := j) (j := j) a b h
  let e := IsFiltered.coeqHom v w
  have he := IsFiltered.coeq_condition v w
  refine ⟨(IsFiltered.coeq v w).unop.1, (v ≫ e).unop.1, (IsFiltered.coeq v w).unop.2,
    (v ≫ e).unop.2, ?_⟩
  have h₁ := hvw =≫ ((Functor.Elements.π Φ.fiber).op ⋙ F).map e
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, ← he] at h₁
  exact h₁

end Germs

variable {E B : Cᵒᵖ ⥤ SSet.{u}} (p : E ⟶ B)

/-- A square from `i : K ⟶ L`, with `K` and `L` finitely presentable, to a map of stalks comes
from a square on some neighborhood. -/
theorem exists_square_of_presheafFiber_square (Φ : GrothendieckTopology.Point.{u} J)
    {K L : SSet.{u}} [IsFinitelyPresentable.{u} K] [IsFinitelyPresentable.{u} L] (i : K ⟶ L)
    (a : K ⟶ Φ.presheafFiber.obj E) (b : L ⟶ Φ.presheafFiber.obj B)
    (h : i ≫ b = a ≫ Φ.presheafFiber.map p) :
    ∃ (X : C) (s : Φ.fiber.obj X) (a' : K ⟶ E.obj (op X)) (b' : L ⟶ B.obj (op X)),
      i ≫ b' = a' ≫ p.app (op X) ∧ a' ≫ Φ.toPresheafFiber X s E = a ∧
        b' ≫ Φ.toPresheafFiber X s B = b := by
  obtain ⟨X, s, a₁, rfl⟩ := exists_comp_toPresheafFiber_eq Φ a
  obtain ⟨Y, g, t, b, rfl, rfl⟩ := exists_comp_toPresheafFiber_eq_over Φ b s
  have hY : (i ≫ b) ≫ Φ.toPresheafFiber Y t B =
      (a₁ ≫ E.map g.op ≫ p.app (op Y)) ≫ Φ.toPresheafFiber Y t B := by
    simp only [Category.assoc]
    rw [h, ← Φ.toPresheafFiber_naturality, Φ.toPresheafFiber_w_assoc, Category.assoc]
  obtain ⟨Z, k, r, rfl, hZ⟩ := exists_comp_map_eq_of_comp_toPresheafFiber_eq Φ t hY
  refine ⟨Z, r, a₁ ≫ E.map g.op ≫ E.map k.op, b ≫ B.map k.op, ?_, ?_, ?_⟩
  · simp only [Category.assoc] at hZ ⊢
    rw [hZ, p.naturality k.op]
  · simp only [Category.assoc, Φ.toPresheafFiber_w]
  · simp only [Category.assoc, Φ.toPresheafFiber_w]

/-- Local lifting gives lifting on every stalk. -/
theorem HasLocalSimplicialLifts.hasStrictLift_presheafFiber (hp : HasLocalSimplicialLifts J p)
    (Φ : GrothendieckTopology.Point.{u} J) {n : ℕ} (a : (∂Δ[n] : SSet.{u}) ⟶ Φ.presheafFiber.obj E)
    (b : (Δ[n] : SSet.{u}) ⟶ Φ.presheafFiber.obj B)
    (h : (SSet.boundary n).ι ≫ b = a ≫ Φ.presheafFiber.map p) :
    HasStrictLift (Φ.presheafFiber.map p) a b := by
  obtain ⟨X, s, a, b, hab, rfl, rfl⟩ := exists_square_of_presheafFiber_square p Φ _ a b h
  obtain ⟨Y, g, ⟨l, hl₁, hl₂⟩, t, rfl⟩ := Φ.jointly_surjective _ (hp X n a b hab) s
  refine ⟨l ≫ Φ.toPresheafFiber Y t E, ?_, ?_⟩
  · rw [← Category.assoc, hl₁, Category.assoc, Φ.toPresheafFiber_w]
  · rw [Category.assoc, Φ.toPresheafFiber_naturality, ← Category.assoc, hl₂, Category.assoc,
      Φ.toPresheafFiber_w]

/-- For a conservative family of points, lifting on the stalks gives local lifting. -/
theorem hasLocalSimplicialLifts_of_presheafFiber
    {P : ObjectProperty (GrothendieckTopology.Point.{u} J)} (hP : P.IsConservativeFamilyOfPoints)
    (hp : ∀ Φ, P Φ → ∀ (n : ℕ) (a : (∂Δ[n] : SSet.{u}) ⟶ Φ.presheafFiber.obj E)
      (b : (Δ[n] : SSet.{u}) ⟶ Φ.presheafFiber.obj B),
      (SSet.boundary n).ι ≫ b = a ≫ Φ.presheafFiber.map p →
        HasStrictLift (Φ.presheafFiber.map p) a b) :
    HasLocalSimplicialLifts J p := by
  intro X n
  refine (isLocallySurjective_liftToSq_iff J (SSet.boundary.{u} n).ι p).1
    (hP.jointly_reflect_isLocallySurjective _ (fun Φ t ↦ ?_)) X
  obtain ⟨Y, s, ⟨⟨a, b⟩, hab⟩, rfl⟩ :=
    Φ.obj.toPresheafFiber_jointly_surjective (A := Type u) t
  obtain ⟨l, hl₁, hl₂⟩ := hp Φ.obj Φ.property n (a ≫ Φ.obj.toPresheafFiber Y s E)
    (b ≫ Φ.obj.toPresheafFiber Y s B) (by
      rw [Category.assoc, Φ.obj.toPresheafFiber_naturality, ← Category.assoc, hab, Category.assoc])
  obtain ⟨Z, g, r, l, rfl, rfl⟩ := exists_comp_toPresheafFiber_eq_over Φ.obj l s
  obtain ⟨W, k, r, rfl, h₁⟩ := exists_comp_map_eq_of_comp_toPresheafFiber_eq Φ.obj r
    (a := (SSet.boundary n).ι ≫ l) (b := a ≫ E.map g.op) (by
      rw [Category.assoc, hl₁, Category.assoc, Φ.obj.toPresheafFiber_w])
  obtain ⟨V, m, r, rfl, h₂⟩ := exists_comp_map_eq_of_comp_toPresheafFiber_eq Φ.obj r
    (a := (l ≫ p.app (op Z)) ≫ B.map k.op) (b := (b ≫ B.map g.op) ≫ B.map k.op) (by
      rw [Category.assoc, Φ.obj.toPresheafFiber_w, Category.assoc,
        ← Φ.obj.toPresheafFiber_naturality, ← Category.assoc, hl₂]
      simp only [Category.assoc, Φ.obj.toPresheafFiber_w])
  refine ⟨Φ.obj.toPresheafFiber V r (homPresheaf Δ[n] E) (l ≫ E.map k.op ≫ E.map m.op), ?_⟩
  refine (Φ.obj.toPresheafFiber_naturality_apply
    (liftToSq (SSet.boundary.{u} n).ι p) V r _).trans ?_
  have hV : (liftToSq (SSet.boundary.{u} n).ι p).app (op V) (l ≫ E.map k.op ≫ E.map m.op) =
      (sqPresheaf (SSet.boundary.{u} n).ι p).map (m ≫ k ≫ g).op ⟨⟨a, b⟩, hab⟩ := by
    apply Subtype.ext
    apply Prod.ext
    · change (SSet.boundary n).ι ≫ l ≫ E.map k.op ≫ E.map m.op = a ≫ E.map (m ≫ k ≫ g).op
      rw [← Category.assoc, ← Category.assoc, h₁]
      simp only [op_comp, Functor.map_comp, Category.assoc]
    · change (l ≫ E.map k.op ≫ E.map m.op) ≫ p.app (op V) = b ≫ B.map (m ≫ k ≫ g).op
      simp only [op_comp, Functor.map_comp, Category.assoc] at h₂ ⊢
      rw [← h₂, p.naturality, p.naturality_assoc]
  refine (congrArg _ hV).trans ((Φ.obj.toPresheafFiber_w_apply (m ≫ k ≫ g) r _ _).trans ?_)
  simp only [Functor.map_comp]
  rfl

/-- A Kan fibration is a weak homotopy equivalence iff it lifts against the boundary
inclusions. -/
theorem simplicialGeometricWeakEquivalences_iff_hasStrictLift {X Y : SSet.{u}} (q : X ⟶ Y)
    [Fibration q] :
    simplicialGeometricWeakEquivalences q ↔
      ∀ (n : ℕ) (a : (∂Δ[n] : SSet.{u}) ⟶ X) (b : (Δ[n] : SSet.{u}) ⟶ Y),
        (SSet.boundary n).ι ≫ b = a ≫ q → HasStrictLift q a b := by
  rw [← rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration]
  constructor
  · intro h n a b hab
    have := h (SSet.boundary n).ι (.infer_property _)
    have sq : CommSq a (SSet.boundary n).ι q b := ⟨hab.symm⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro h
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨l, hl₁, hl₂⟩ := h n a b sq.w.symm
    exact ⟨⟨⟨l, hl₁, hl₂⟩⟩⟩

section Stalks

variable (Φ : GrothendieckTopology.Point.{u} J)

/-- Stalks preserve sectionwise weak homotopy equivalences. -/
theorem simplicialGeometricWeakEquivalences_presheafFiber_map {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)
    (hf : ∀ c, simplicialGeometricWeakEquivalences (f.app c)) :
    simplicialGeometricWeakEquivalences (Φ.presheafFiber.map f) :=
  simplicialGeometricWeakEquivalences_colimMap_of_filtered
    (Functor.whiskerLeft (Functor.Elements.π Φ.fiber).op f) (fun _ ↦ hf _)

/-- Stalks preserve sectionwise Kan fibrations. -/
theorem fibration_presheafFiber_map (hp : ∀ c, Fibration (p.app c)) :
    Fibration (Φ.presheafFiber.map p) :=
  SSet.fibration_colimMap_of_filtered
    (Functor.whiskerLeft (Functor.Elements.π Φ.fiber).op p) (fun _ ↦ hp _)

end Stalks

variable {F G : Cᵒᵖ ⥤ SSet.{u}} (f : F ⟶ G)

/-- A map of simplicial presheaves can be replaced by a sectionwise Kan fibration, without changing
whether it is a local equivalence or a weak homotopy equivalence on a given stalk. -/
private theorem exists_kanFibration_replacement :
    ∃ (E B : Cᵒᵖ ⥤ SSet.{u}) (p : E ⟶ B), (∀ c, Fibration (p.app c)) ∧
      (IsLocalEquivalence J f ↔ HasLocalSimplicialLifts J p) ∧
      ∀ Φ : GrothendieckTopology.Point.{u} J,
        simplicialGeometricWeakEquivalences (Φ.presheafFiber.map f) ↔
          simplicialGeometricWeakEquivalences (Φ.presheafFiber.map p) := by
  have hB (H : Cᵒᵖ ⥤ SSet.{u}) (c) : ((H ⋙ filteredColimitKanReplacement).obj c).KanComplex :=
    kanComplex_filteredColimitKanReplacement (H.obj c)
  obtain ⟨E, i, p, fac, h⟩ := exists_compatibleKanFibrationReplacement
    (Functor.whiskerRight f filteredColimitKanReplacement.{u}) (hB F) (hB G)
  have hw {X Y : SSet.{u}} (j : X ⟶ Y) (hj : anodyneExtensions j) :
      simplicialGeometricWeakEquivalences j :=
    ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 hj).2
  let a : F ⟶ E := Functor.whiskerLeft F filteredColimitKanReplacementUnit ≫ i
  let b : G ⟶ G ⋙ filteredColimitKanReplacement :=
    Functor.whiskerLeft G filteredColimitKanReplacementUnit
  have w : f ≫ b = a ≫ p := by
    rw [Category.assoc, fac]
    ext1
    funext c
    exact filteredColimitKanReplacementUnit.naturality (f.app c)
  have ha (c) : simplicialGeometricWeakEquivalences (a.app c) := by
    have h₁ := hw _ (anodyneExtensions_filteredColimitKanReplacementUnit (F.obj c))
    have h₂ := hw _ (h c).2.1
    rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h₁ h₂ ⊢
    change IsIso (toKanHomotopyCategory.map
      (filteredColimitKanReplacementUnit.app (F.obj c) ≫ i.app c))
    rw [Functor.map_comp]
    infer_instance
  have hb (c) : simplicialGeometricWeakEquivalences (b.app c) :=
    hw _ (anodyneExtensions_filteredColimitKanReplacementUnit (G.obj c))
  refine ⟨E, _, p, fun c ↦ (h c).2.2.2, ?_, fun Φ ↦ ?_⟩
  · exact (isLocalEquivalence_iff_of_diagramWeakEquivSquare J w ha hb).trans
      (isLocalEquivalence_iff_hasLocalSimplicialLifts J p (fun c ↦ (h c).1) (hB G)
        fun c ↦ (h c).2.2.2)
  · have h₁ := simplicialGeometricWeakEquivalences_presheafFiber_map Φ a ha
    have h₂ := simplicialGeometricWeakEquivalences_presheafFiber_map Φ b hb
    have e := congrArg (fun q ↦ toKanHomotopyCategory.map (Φ.presheafFiber.map q)) w
    simp only [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map] at h₁ h₂ ⊢
    simp only [Functor.map_comp] at e
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (Φ.presheafFiber.map b)), e,
      isIso_comp_left_iff]

/-- A local equivalence induces weak homotopy equivalences on the stalks at all points. -/
theorem IsLocalEquivalence.presheafFiber_map {f : F ⟶ G} (hf : IsLocalEquivalence J f)
    (Φ : GrothendieckTopology.Point.{u} J) :
    simplicialGeometricWeakEquivalences (Φ.presheafFiber.map f) := by
  obtain ⟨E, B, p, hp, hJ, hS⟩ := exists_kanFibration_replacement (J := J) f
  have := fibration_presheafFiber_map p Φ hp
  exact (hS Φ).2 ((simplicialGeometricWeakEquivalences_iff_hasStrictLift _).2
    fun _ a b h ↦ (hJ.1 hf).hasStrictLift_presheafFiber p Φ a b h)

/-- **HTT Remark 6.5.2.2** for one conservative family of points of the site: a map is a local
equivalence iff it is a weak homotopy equivalence on the stalks at the points of the family. -/
theorem isLocalEquivalence_iff_of_isConservativeFamilyOfPoints
    {P : ObjectProperty (GrothendieckTopology.Point.{u} J)}
    (hP : P.IsConservativeFamilyOfPoints) :
    IsLocalEquivalence J f ↔
      ∀ Φ, P Φ → simplicialGeometricWeakEquivalences (Φ.presheafFiber.map f) := by
  refine ⟨fun hf Φ _ ↦ hf.presheafFiber_map Φ, fun h ↦ ?_⟩
  obtain ⟨E, B, p, hp, hJ, hS⟩ := exists_kanFibration_replacement (J := J) f
  refine hJ.2 (hasLocalSimplicialLifts_of_presheafFiber p hP fun Φ hΦ ↦ ?_)
  have := fibration_presheafFiber_map p Φ hp
  exact (simplicialGeometricWeakEquivalences_iff_hasStrictLift _).1 ((hS Φ).1 (h Φ hΦ))

/-- If the site has enough points in the sense of Mathlib, a map is a local equivalence iff it is a
weak homotopy equivalence on the stalks at all points of the site. -/
theorem isLocalEquivalence_iff_forall_presheafFiber [GrothendieckTopology.HasEnoughPoints.{u} J] :
    IsLocalEquivalence J f ↔ ∀ Φ : GrothendieckTopology.Point.{u} J,
      simplicialGeometricWeakEquivalences (Φ.presheafFiber.map f) := by
  obtain ⟨P, -, hP⟩ := GrothendieckTopology.HasEnoughPoints.exists_objectProperty.{u} J
  exact ⟨fun hf Φ ↦ hf.presheafFiber_map Φ, fun h ↦
    (isLocalEquivalence_iff_of_isConservativeFamilyOfPoints f hP).2 fun Φ _ ↦ h Φ⟩

/-! ### Points of the topos of sheaves -/

namespace SheafToposPoint

variable (x : SheafToposPoint J)

/-- The stalk `F_x` of a simplicial presheaf at a point `x` of the topos of sheaves of sets: its
set of `n`-simplices is the inverse image of the sheafification of `F_n`. -/
@[expose] def simplicialStalkObj (F : Cᵒᵖ ⥤ SSet.{u}) : SSet.{u} where
  obj n := x.presheafStalk.obj (F ⋙ (evaluation _ _).obj n)
  map a := x.presheafStalk.map (Functor.whiskerLeft F ((evaluation _ _).map a))
  map_id n := by
    rw [CategoryTheory.Functor.map_id]
    exact x.presheafStalk.map_id _
  map_comp a b := by
    rw [← Functor.map_comp, Functor.map_comp]
    rfl

/-- The stalk functor `F ↦ F_x` on simplicial presheaves. -/
@[expose] def simplicialStalk : (Cᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj F := x.simplicialStalkObj F
  map {F G} f :=
    { app n := x.presheafStalk.map (Functor.whiskerRight f ((evaluation _ _).obj n))
      naturality n m a := by
        have h : Functor.whiskerLeft F ((evaluation _ _).map a) ≫
            Functor.whiskerRight f ((evaluation _ _).obj m) =
              Functor.whiskerRight f ((evaluation _ _).obj n) ≫
                Functor.whiskerLeft G ((evaluation _ _).map a) := by
          ext c s
          exact ConcreteCategory.congr_hom ((f.app c).naturality a) s
        exact ((x.presheafStalk.map_comp _ _).symm.trans (congrArg _ h)).trans
          (x.presheafStalk.map_comp _ _) }
  map_id F := by
    apply SSet.hom_ext
    intro n
    exact x.presheafStalk.map_id _
  map_comp {F G H} f g := by
    apply SSet.hom_ext
    intro n
    exact x.presheafStalk.map_comp (Functor.whiskerRight f ((evaluation _ _).obj n))
      (Functor.whiskerRight g ((evaluation _ _).obj n))

/-- The map `F(X) → F_x` given by a point `s` of the fiber over `X`. -/
@[expose] def simplicialGerm (F : Cᵒᵖ ⥤ SSet.{u}) (X : C) (s : x.toSitePoint.fiber.obj X) :
    F.obj (op X) ⟶ x.simplicialStalk.obj F where
  app n := x.germ (F ⋙ (evaluation _ _).obj n) X s
  naturality _ _ a := (x.germ_naturality (Functor.whiskerLeft F ((evaluation _ _).map a)) X s).symm

/-- The comparison from the filtered colimit of sections to the stalk. -/
@[expose] def fiberToSimplicialStalk (F : Cᵒᵖ ⥤ SSet.{u}) :
    x.toSitePoint.presheafFiber.obj F ⟶ x.simplicialStalk.obj F :=
  x.toSitePoint.presheafFiberDesc (x.simplicialGerm F) (fun X Y g s ↦ by
    apply SSet.hom_ext
    intro n
    exact x.map_germ (F ⋙ (evaluation _ _).obj n) g s)

/-- The comparison `fiberToSimplicialStalk` takes germs to germs. -/
@[reassoc]
theorem toPresheafFiber_fiberToSimplicialStalk (F : Cᵒᵖ ⥤ SSet.{u}) (X : C)
    (s : x.toSitePoint.fiber.obj X) :
    x.toSitePoint.toPresheafFiber X s F ≫ x.fiberToSimplicialStalk F = x.simplicialGerm F X s :=
  x.toSitePoint.toPresheafFiber_presheafFiberDesc (x.simplicialGerm F) _ X s

/-- The comparison `fiberToSimplicialStalk` is natural. -/
theorem fiberToSimplicialStalk_naturality (f : F ⟶ G) :
    x.toSitePoint.presheafFiber.map f ≫ x.fiberToSimplicialStalk G =
      x.fiberToSimplicialStalk F ≫ x.simplicialStalk.map f := by
  apply GrothendieckTopology.Point.presheafFiber_hom_ext
  intro X s
  rw [x.toSitePoint.toPresheafFiber_naturality_assoc, toPresheafFiber_fiberToSimplicialStalk,
    toPresheafFiber_fiberToSimplicialStalk_assoc]
  apply SSet.hom_ext
  intro n
  exact (x.germ_naturality (Functor.whiskerRight f ((evaluation _ _).obj n)) X s).symm

/-- The comparison from the filtered colimit of sections to the stalk is an isomorphism. -/
instance isIso_fiberToSimplicialStalk (F : Cᵒᵖ ⥤ SSet.{u}) :
    IsIso (x.fiberToSimplicialStalk F) := by
  have (n : SimplexCategoryᵒᵖ) : IsIso ((x.fiberToSimplicialStalk F).app n) := by
    let ev : SSet.{u} ⥤ Type u := (evaluation _ _).obj n
    have e : (x.toSitePoint.presheafFiberCompIso ev).hom.app F ≫
        (x.fiberToSimplicialStalk F).app n = x.fiberToStalk.app (F ⋙ ev) := by
      apply GrothendieckTopology.Point.presheafFiber_hom_ext
      intro X s
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (x.toSitePoint.toPresheafFiber_presheafFiberCompIso_hom_app ev X s F)).trans ?_)
      exact (congrArg ev.map (x.toPresheafFiber_fiberToSimplicialStalk F X s)).trans
        (x.toPresheafFiber_fiberToStalk (F ⋙ ev) X s).symm
    have : IsIso ((x.toSitePoint.presheafFiberCompIso ev).hom.app F ≫
        (x.fiberToSimplicialStalk F).app n) := by
      rw [e]
      exact x.isIso_fiberToStalk_app (F ⋙ ev)
    exact IsIso.of_isIso_comp_left ((x.toSitePoint.presheafFiberCompIso ev).hom.app F) _
  exact NatIso.isIso_of_isIso_app _

/-- The stalk at a point of the topos is the stalk at the corresponding point of the site. -/
def presheafFiberIsoSimplicialStalk :
    x.toSitePoint.presheafFiber (A := SSet.{u}) ≅ x.simplicialStalk :=
  NatIso.ofComponents (fun F ↦ asIso (x.fiberToSimplicialStalk F))
    (fun f ↦ x.fiberToSimplicialStalk_naturality f)

/-- Weak homotopy equivalences can be tested on either form of the stalk. -/
theorem simplicialGeometricWeakEquivalences_simplicialStalk_map_iff (f : F ⟶ G) :
    simplicialGeometricWeakEquivalences (x.simplicialStalk.map f) ↔
      simplicialGeometricWeakEquivalences (x.toSitePoint.presheafFiber.map f) :=
  (simplicialGeometricWeakEquivalences.arrow_mk_iso_iff
    (((Functor.mapArrowFunctor _ _).mapIso x.presheafFiberIsoSimplicialStalk).app
      (Arrow.mk f))).symm

end SheafToposPoint

/-- A local equivalence induces weak homotopy equivalences on the stalks at all points of the topos
of sheaves of sets, whether or not there are enough points. -/
theorem IsLocalEquivalence.simplicialStalk_map {f : F ⟶ G} (hf : IsLocalEquivalence J f)
    (x : SheafToposPoint J) :
    simplicialGeometricWeakEquivalences (x.simplicialStalk.map f) :=
  (x.simplicialGeometricWeakEquivalences_simplicialStalk_map_iff f).2
    (hf.presheafFiber_map x.toSitePoint)

/-- **HTT Remark 6.5.2.2** for one conservative family of points of the topos `X` of sheaves of
sets. -/
theorem isLocalEquivalence_iff_of_jointlyReflectIsomorphisms {ι : Type*}
    (x : ι → SheafToposPoint J)
    (hx : JointlyReflectIsomorphisms fun i ↦ (x i).inverseImage) :
    IsLocalEquivalence J f ↔
      ∀ i, simplicialGeometricWeakEquivalences ((x i).simplicialStalk.map f) := by
  refine ⟨fun hf i ↦ hf.simplicialStalk_map (x i), fun h ↦ ?_⟩
  refine (isLocalEquivalence_iff_of_isConservativeFamilyOfPoints f
    (isConservativeFamilyOfPoints_toSitePoint x hx)).2 ?_
  rintro _ ⟨i⟩
  exact ((x i).simplicialGeometricWeakEquivalences_simplicialStalk_map_iff f).1 (h i)

/-- **HTT Remark 6.5.2.2.** Suppose that the topos `X` of sheaves of sets on `(C, J)` has enough
points. Then a map `F ⟶ G` of simplicial presheaves is a local equivalence iff `F_x ⟶ G_x` is a
weak homotopy equivalence for every point `x` of `X`. -/
theorem isLocalEquivalence_iff_forall_simplicialStalk (hJ : SheafToposHasEnoughPoints J) :
    IsLocalEquivalence J f ↔ ∀ x : SheafToposPoint J,
      simplicialGeometricWeakEquivalences (x.simplicialStalk.map f) :=
  isLocalEquivalence_iff_of_jointlyReflectIsomorphisms f id hJ

end

end HigherToposTheory.LocalModelStructure
