module

public import HigherToposTheory.Chapter6.ConstantConeShapes
public import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter5.ArrowLimits
import all HigherToposTheory.Chapter6.LimitsInSlices
import all HigherToposTheory.Chapter6.CechMonomorphism

/-!
# Constant cones in the slice over a limit of a constant diagram

For `δ : v → v ^ L` the constant map of a cotensor, the constant map `δ → δ ^ K` in the slice over
`v ^ L` is the constant map `v → v ^ (K ⋆ L)`. With `L` two points and `K` a sphere this compares
the homotopy groups of a morphism with those of its diagonal.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (simplicialJoinAssociator
  simplicialJoinInl_comp_associator simplicialJoinMapInl_comp_associator)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {D K L : SSet.{u}}

private theorem mapInl_joinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq]
  exact (simplicialJoinInl_comp_associator X Y Z).symm

private theorem mapInr_joinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) := by
  rw [Iso.comp_inv_eq]
  exact (simplicialJoinMapInl_comp_associator X Y Z).symm

private theorem inl_joinAssoc_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (joinAssoc X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [← mapInl_joinAssoc_inv, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]

/-- The diagram on `K ⋆ L` given by a constant diagram at the constant diagram. -/
private theorem overcategoryJoinDiagram_const {T : SSet.{u}} (v : D _⦋0⦌) (hv) :
    overcategoryJoinDiagram (SSet.const v : L ⟶ D) (SSet.const
      ((simplicialOvercategoryVertexEquiv (SSet.const v : L ⟶ D)).symm ⟨SSet.const v, hv⟩) :
        T ⟶ _) = SSet.const v := by
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from T), overcategoryJoinDiagram_comp]
  have h : overcategoryJoinDiagram (SSet.const v : L ⟶ D) (SSet.const
      ((simplicialOvercategoryVertexEquiv (SSet.const v : L ⟶ D)).symm ⟨SSet.const v, hv⟩) :
        (Δ[0] : SSet.{u}) ⟶ _) = SSet.const v := by
    rw [← SSet.yonedaEquiv_symm_zero, overcategoryJoinDiagram,
      ← simplicialOvercategoryVertexEquiv_apply_val, Equiv.apply_symm_apply]
  rw [h, SSet.comp_const]

/-- A morphism of cones from the constant cone, as an object of the slice over its target. -/
private def conePoint {v : D _⦋0⦌} {q : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ D}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) L ⟶ D} (h : IsConstantConeMorphism v q κ) :
    (simplicialOvercategory q) _⦋0⦌ :=
  (simplicialOvercategoryVertexEquiv q).symm
    ⟨(joinAssoc Δ[0] Δ[0] L).inv ≫
      simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 L) ≫ κ, by
      rw [← Category.assoc, inr_joinAssoc_inv, ← Category.assoc, ← Functor.map_comp, prod_comp,
        Category.id_comp, ← h.target]
      congr 3
      change simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom = _
      rw [← CechTruncation.δ_zero_comp_simplicialJoinStdIso_inv, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]⟩

private theorem conePoint_restrict_inl {v : D _⦋0⦌} {q : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ D}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) L ⟶ D} (h : IsConstantConeMorphism v q κ)
    (hi : simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q =
      SSet.const (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q))) :
    (simplicialOvercategoryRestrict _ hi).app (op ⦋0⦌) (conePoint h) =
      overcategoryVertex h.apexEdge := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryVertexEquiv_overcategoryVertex,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    conePoint, Equiv.apply_symm_apply, ← Category.assoc, mapInl_joinAssoc_inv, ← Category.assoc,
    simplicialJoinInl_naturality, h.yonedaEquiv_symm_apexEdge_edge, Category.assoc]

private theorem conePoint_restrict_inr {v : D _⦋0⦌} {q : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ D}
    {κ : simplicialJoin (Δ[1] : SSet.{u}) L ⟶ D} (h : IsConstantConeMorphism v q κ) :
    (simplicialOvercategoryRestrict _ h.inr_comp_target).app (op ⦋0⦌) (conePoint h) =
      (simplicialOvercategoryVertexEquiv (SSet.const v : L ⟶ D)).symm
        ⟨SSet.const v, SSet.comp_const _ _⟩ := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [Equiv.apply_symm_apply,
    simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
    conePoint, Equiv.apply_symm_apply, ← Category.assoc, mapInr_joinAssoc_inv, ← Category.assoc,
    ← Functor.map_comp, prod_comp, Category.id_comp]
  have hs : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
    rw [← CechTruncation.δ_one_comp_simplicialJoinStdIso_inv, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  rw [hs, h.source]

/-- **Iterated cotensors.** Let `κ` be a morphism from the constant cone at `v` to a limit cone `q`
of shape `L`, so that its edge between the cone points is the map `δ : v → v ^ L`. Suppose that `v`
has a cotensor with `K ⋆ L`. Then the object `δ` of the slice over `v ^ L` has a cotensor with `K`,
and the morphism of cones `κ'` which defines its constant map is, in `D`, the restriction to `K` of
the one for `v` and `K ⋆ L`. In particular the constant maps agree as edges of `D`. -/
theorem IsConstantConeMorphism.exists_iterated_restrict
    [D.Quasicategory] {v : D _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ D} {κ : simplicialJoin (Δ[1] : SSet.{u}) L ⟶ D}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q)
    (hK : ∃ R : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K L) ⟶ D,
      simplicialJoinInr _ _ ≫ R = SSet.const v ∧ IsLimitDiagram R) :
    ∃ (q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory (SSet.const
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q)) : (Δ[0] : SSet.{u}) ⟶ D))
      (κ' : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ simplicialOvercategory (SSet.const
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q)) : (Δ[0] : SSet.{u}) ⟶ D))
      (h' : IsConstantConeMorphism (overcategoryVertex h.apexEdge) q' κ')
      (R : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K L) ⟶ D)
      (ρ : simplicialJoin (Δ[1] : SSet.{u}) (simplicialJoin K L) ⟶ D)
      (hρ : IsConstantConeMorphism v R ρ),
      IsLimitDiagram q' ∧ IsLimitDiagram R ∧
        SSet.yonedaEquiv.symm h'.apexEdge.edge ≫ simplicialOvercategoryProjection _ =
          SSet.yonedaEquiv.symm hρ.apexEdge.edge ∧
        κ' ≫ simplicialOvercategoryProjection _ =
          simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ simplicialJoinInl K L) ≫ ρ := by
  let c : L ⟶ D := SSet.const v
  let v₀ := (simplicialOvercategoryVertexEquiv c).symm ⟨SSet.const v, SSet.comp_const _ _⟩
  let P : (Δ[0] : SSet.{u}) ⟶ D :=
    SSet.const (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q))
  have hi : simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q = P := by
    dsimp only [P]
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  let r := simplicialOvercategoryRestrict _ h.inr_comp_target
  let s := simplicialOvercategoryRestrict _ hi
  let : (simplicialOvercategory c).Quasicategory := quasicategory_simplicialOvercategory c
  let : (simplicialOvercategory q).Quasicategory := quasicategory_simplicialOvercategory q
  let : (simplicialOvercategory P).Quasicategory := quasicategory_simplicialOvercategory P
  have hr : trivialKanFibrations r := by
    have key {d : L ⟶ D} (hd : simplicialJoinInr _ _ ≫ q = d) :
        trivialKanFibrations (simplicialOvercategoryRestrict _ hd) := by
      subst hd
      exact (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict q).1 hlim
    exact key _
  have hs : trivialKanFibrations s :=
    Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _
      (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point L) _
  have hcat {A B : SSet.{u}} {f : A ⟶ B} (hf : trivialKanFibrations f) :
      categoricalEquivalences f := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hf
    exact categoricalEquivalence_of_rlp_monomorphisms hf
  -- A limit cone in the slice over the constant diagram.
  obtain ⟨R₀, hR₀, hR₀lim⟩ := hK
  obtain ⟨Q₀, hQ₀, -, hQ₀lim⟩ := exists_limitDiagram_overcategory c (SSet.const v₀ : K ⟶ _)
    (hR₀.trans (overcategoryJoinDiagram_const v _).symm) hR₀lim
  -- Its lift to the slice over `q`.
  have sq : CommSq (SSet.const (conePoint h) : K ⟶ _)
      (simplicialJoinInr (Δ[0] : SSet.{u}) K) r Q₀ :=
    ⟨by rw [SSet.const_comp, hQ₀]; exact congrArg SSet.const (conePoint_restrict_inr h)⟩
  have : Mono (simplicialJoinInr (Δ[0] : SSet.{u}) K) :=
    LeanFormalizations.Quasicategories.mono_inr _ _
  have : sq.HasLift := (trivialKanFibrations_eq_rlp_monomorphisms ▸ hr) _
    (MorphismProperty.monomorphisms.infer_property _) |>.sq_hasLift sq
  have hQlim : IsLimitDiagram sq.lift := by
    rw [← isLimitDiagram_comp_iff_of_categoricalEquivalences (hcat hr), sq.fac_right]
    exact hQ₀lim
  obtain ⟨κQ, hκQ⟩ := hQlim.exists_isConstantConeMorphism sq.fac_left
  have hκr := hκQ.comp r
  have hvr : r.app (op ⦋0⦌) (conePoint h) = v₀ := conePoint_restrict_inr h
  rw [hvr, sq.fac_right] at hκr
  have h' := hκQ.comp s
  have hvs : s.app (op ⦋0⦌) (conePoint h) = overcategoryVertex h.apexEdge :=
    conePoint_restrict_inl h hi
  rw [hvs] at h'
  have hρ : IsConstantConeMorphism v (overcategoryAmbientCone c Q₀)
      ((joinAssoc (Δ[1] : SSet.{u}) K L).inv ≫ overcategoryJoinDiagram c (κQ ≫ r)) := by
    have hn (i : Fin 2) : simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (simplicialJoin K L)) ≫
        (joinAssoc (Δ[1] : SSet.{u}) K L).inv ≫ overcategoryJoinDiagram c (κQ ≫ r) =
          (joinAssoc (Δ[0] : SSet.{u}) K L).inv ≫ overcategoryJoinDiagram c
            (simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 K) ≫ κQ ≫ r) := by
      rw [← Category.assoc, ← joinAssoc_inv_naturality, Category.assoc,
        ← overcategoryJoinDiagram_comp]
    constructor
    · rw [hn, hκr.source, overcategoryJoinDiagram_const, SSet.comp_const]
    · rw [hn, hκr.target]
      rfl
  have hsp : s ≫ simplicialOvercategoryProjection P = simplicialOvercategoryProjection q :=
    simplicialOvercategoryRestrict_projection _ hi
  have hrp : r ≫ simplicialOvercategoryProjection c = simplicialOvercategoryProjection q :=
    simplicialOvercategoryRestrict_projection _ _
  refine ⟨_, _, h', _, _, hρ, (isLimitDiagram_comp_iff_of_categoricalEquivalences (hcat hs) _).2
    hQlim,
    (isLimitDiagram_overcategory_iff c Q₀).1 hQ₀lim, ?_, ?_⟩
  · rw [h'.yonedaEquiv_symm_apexEdge_edge, hρ.yonedaEquiv_symm_apexEdge_edge,
      ← Category.assoc (simplicialJoinInl _ (simplicialJoin K L)), inl_joinAssoc_inv,
      Category.assoc (simplicialJoinInl _ _) (simplicialJoinInl _ _),
      simplicialJoinInl_overcategoryJoinDiagram, Category.assoc κQ, hrp]
    exact (Category.assoc _ _ _).trans (congrArg (simplicialJoinInl (Δ[1] : SSet.{u}) K ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (κQ ≫ ·) hsp)))
  · rw [← Category.assoc (simplicialJoinBifunctor.map _), mapInl_joinAssoc_inv,
      simplicialJoinInl_overcategoryJoinDiagram]
    exact (Category.assoc _ _ _).trans ((congrArg (κQ ≫ ·) (hsp.trans hrp.symm)).trans
      (Category.assoc _ _ _).symm)

/-- **Iterated cotensors.** Let `κ` be a morphism from the constant cone at `v` to a limit cone `q`
of shape `L`, so that its edge between the cone points is the map `δ : v → v ^ L`. Suppose that `v`
has a cotensor with `K ⋆ L`. Then the object `δ` of the slice over `v ^ L` has a cotensor with `K`,
and the constant map of this cotensor is, as an edge of `D`, the constant map of `v` for
`K ⋆ L`. -/
theorem IsConstantConeMorphism.exists_iterated [D.Quasicategory] {v : D _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u}) L ⟶ D} {κ : simplicialJoin (Δ[1] : SSet.{u}) L ⟶ D}
    (h : IsConstantConeMorphism v q κ) (hlim : IsLimitDiagram q)
    (hK : ∃ R : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K L) ⟶ D,
      simplicialJoinInr _ _ ≫ R = SSet.const v ∧ IsLimitDiagram R) :
    ∃ (q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialOvercategory (SSet.const
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q)) : (Δ[0] : SSet.{u}) ⟶ D))
      (κ' : simplicialJoin (Δ[1] : SSet.{u}) K ⟶ simplicialOvercategory (SSet.const
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) L ≫ q)) : (Δ[0] : SSet.{u}) ⟶ D))
      (h' : IsConstantConeMorphism (overcategoryVertex h.apexEdge) q' κ')
      (R : simplicialJoin (Δ[0] : SSet.{u}) (simplicialJoin K L) ⟶ D)
      (ρ : simplicialJoin (Δ[1] : SSet.{u}) (simplicialJoin K L) ⟶ D)
      (hρ : IsConstantConeMorphism v R ρ),
      IsLimitDiagram q' ∧ IsLimitDiagram R ∧
        SSet.yonedaEquiv.symm h'.apexEdge.edge ≫ simplicialOvercategoryProjection _ =
          SSet.yonedaEquiv.symm hρ.apexEdge.edge := by
  obtain ⟨q', κ', h', R, ρ, hρ, h₁, h₂, h₃, -⟩ := h.exists_iterated_restrict hlim hK
  exact ⟨q', κ', h', R, ρ, hρ, h₁, h₂, h₃⟩

end

end HigherToposTheory
