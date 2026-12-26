module

public import HigherToposTheory.Chapter4.FixedTargetSliceComparison
public import HigherToposTheory.Chapter6.ConstantConeMappingSets
public import HigherToposTheory.Foundations.FundamentalGroupHomotopyCategory
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter2.UndercategoryFiberLimits
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison
import all HigherToposTheory.Foundations.FundamentalGroupHomotopyCategory
import all HigherToposTheory.Chapter6.ConstantConeMappingSets

/-!
# Loops in a space of morphisms act on the slice

Let `d : t ⟶ x` be an object of the slice of a quasicategory over `x`. A loop at `d` in the space of
morphisms from `t` to `x` is an endomorphism of `d` in the slice which is the identity on `t`.

- `arrowsTo x`: the arrows with target `x`, a model of the slice.
- `coconesToArrows a`: the arrow given by a point of `T` and a cocone under `a : T ⟶ C`.
- `sliceObjectLoop d`: the action of the fundamental group on `d`, with `sliceObjectLoop_mul`,
  `sliceObjectLoop_one` and `map_projection_sliceObjectLoop`.
- `exists_sliceObjectLoop_comp`: the action is natural in `d`.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory CartesianMonoidalCategory
open LeanFormalizations.Quasicategories (arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint
  ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C S S' T T' : SSet.{u}} {x : C _⦋0⦌}

/-- The space of arrows of `C` with target `x`. -/
abbrev arrowsTo (x : C _⦋0⦌) : SSet.{u} :=
  fixedTargetArrowFiber (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)

private def arrowsMk (h : S ⊗ (Δ[1] : SSet.{u}) ⟶ C) (hh : SSet.ι₁ ≫ h = SSet.const x) :
    S ⟶ arrowsTo x :=
  pullback.lift (MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) S).hom ≫ h))
    (stdSimplex.isTerminalObj₀.from S) (by
      refine (curry_arrowEndpoint 1 _).trans ?_
      rw [← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc,
        SymmetricCategory.symmetry_assoc, hh, SSet.comp_const])

private theorem arrowsMk_fst (h : S ⊗ (Δ[1] : SSet.{u}) ⟶ C) (hh : SSet.ι₁ ≫ h = SSet.const x) :
    arrowsMk h hh ≫ pullback.fst _ _ =
      MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) S).hom ≫ h) :=
  pullback.lift_fst _ _ _

private theorem arrowsTo_hom_ext {f g : S ⟶ arrowsTo x}
    (h : f ≫ pullback.fst _ _ = g ≫ pullback.fst _ _) : f = g :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem comp_arrowsMk (k : S' ⟶ S) (h : S ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hh : SSet.ι₁ ≫ h = SSet.const x) :
    k ≫ arrowsMk h hh = arrowsMk (k ▷ Δ[1] ≫ h) (by
      rw [SSet.ι₁_comp_assoc, hh, SSet.comp_const]) := by
  apply arrowsTo_hom_ext
  rw [Category.assoc, arrowsMk_fst, arrowsMk_fst, ← MonoidalClosed.curry_natural_left,
    BraidedCategory.braiding_naturality_right_assoc]

private theorem arrowsMk_congr {h h' : S ⊗ (Δ[1] : SSet.{u}) ⟶ C} (e : h = h')
    (hh : SSet.ι₁ ≫ h = SSet.const x) : arrowsMk h hh = arrowsMk h' (e ▸ hh) := by
  subst e
  rfl

private theorem arrowsMk_source (h : S ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hh : SSet.ι₁ ≫ h = SSet.const x) :
    arrowsMk h hh ≫ pullback.fst _ _ ≫ arrowEndpoint C 0 = SSet.ι₀ ≫ h := by
  rw [← Category.assoc, arrowsMk_fst]
  refine (curry_arrowEndpoint 0 _).trans ?_
  rw [← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc, SymmetricCategory.symmetry_assoc]

/-- The universal cocone. -/
private def coconesCone (a : T ⟶ C) : simplicialJoin T (coconesTo x a) ⟶ C :=
  (simplicialUndercategoryFiberHomEquiv a _ _ (𝟙 _)).1

private theorem inl_coconesCone (a : T ⟶ C) :
    simplicialJoinInl _ _ ≫ coconesCone (x := x) a = a :=
  (simplicialUndercategoryFiberHomEquiv a _ _ (𝟙 _)).2.1

private theorem inr_coconesCone (a : T ⟶ C) :
    simplicialJoinInr _ _ ≫ coconesCone (x := x) a = SSet.const x :=
  (simplicialUndercategoryFiberHomEquiv a _ _ (𝟙 _)).2.2.trans (SSet.comp_const _ _)

private theorem map_coconesCone (a : T ⟶ C) (g : S ⟶ coconesTo x a) :
    simplicialJoinBifunctor.map (𝟙 T ×ₘ g) ≫ coconesCone a =
      (simplicialUndercategoryFiberHomEquiv a _ S g).1 := by
  change _ = (simplicialUndercategoryHomEquiv a S (g ≫ _)).val
  rw [← Category.id_comp (pullback.fst _ _), simplicialUndercategoryHomEquiv_naturality]
  rfl

private theorem map_coconesCone_restrict {a : T ⟶ C} {a' : T' ⟶ C} (k : T' ⟶ T) (h : k ≫ a = a') :
    simplicialJoinBifunctor.map (𝟙 T' ×ₘ coconesRestrict (x := x) k h) ≫ coconesCone a' =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 _) ≫ coconesCone a := by
  rw [map_coconesCone, ← Category.id_comp (coconesRestrict k h),
    simplicialUndercategoryFiberHomEquiv_restrict]
  rfl

private theorem map_whiskerRight_cylinder (f : S ⟶ S') (g : T ⟶ T') (h : simplicialJoin S' T' ⟶ C) :
    (f ⊗ₘ g) ▷ (Δ[1] : SSet.{u}) ≫ fatJoinCylinder S' T' ≫ fatJoinComparison S' T' ≫ h =
      fatJoinCylinder S T ≫ fatJoinComparison S T ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫ h := by
  rw [← fatJoin.cylinder_map_assoc, ← Category.assoc (fatJoin.map f g),
    fatJoinComparison_naturality, Category.assoc]

/-- The arrows to `x` given by the cocones under `a`. -/
def coconesToArrows (a : T ⟶ C) : T ⊗ coconesTo x a ⟶ arrowsTo x :=
  arrowsMk (fatJoinCylinder _ _ ≫ fatJoinComparison _ _ ≫ coconesCone a) (by
    rw [ι₁_fatJoinCylinder_assoc, fatJoinInr_comparison_assoc, inr_coconesCone, SSet.comp_const])

/-- The source of the arrow given by a point of `T` and a cocone under `a` is the value of `a`. -/
theorem coconesToArrows_source (a : T ⟶ C) :
    coconesToArrows (x := x) a ≫ pullback.fst _ _ ≫ arrowEndpoint C 0 = fst _ _ ≫ a := by
  rw [coconesToArrows, arrowsMk_source, ι₀_fatJoinCylinder_assoc, fatJoinInl_comparison_assoc,
    inl_coconesCone]

private theorem whiskerRight_coconesToArrows {a : T ⟶ C} {a' : T' ⟶ C} (k : T' ⟶ T)
    (h : k ≫ a = a') : k ▷ _ ≫ coconesToArrows (x := x) a =
      T' ◁ coconesRestrict (x := x) k h ≫ coconesToArrows a' := by
  rw [coconesToArrows, coconesToArrows, comp_arrowsMk, comp_arrowsMk]
  apply arrowsMk_congr
  rw [← tensorHom_id k, ← id_tensorHom T', map_whiskerRight_cylinder, map_whiskerRight_cylinder,
    map_coconesCone_restrict]

private theorem lift_coconePoint_coconesToArrows (f : T ⟶ constSlice x Δ[0]) :
    lift (𝟙 T) (SSet.const (coconePoint f)) ≫ coconesToArrows _ =
      f ≫ overcategoryToFixedTargetArrowFiber _ := by
  apply arrowsTo_hom_ext
  apply MonoidalClosed.uncurry_injective
  have h₁ := fatOvercategoryFixedTargetIso_hom_fst (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    (f ≫ fatOvercategoryComparison _)
  rw [fatOvercategoryHomEquiv_comparison] at h₁
  rw [overcategoryToFixedTargetArrowFiber]
  simp only [Category.assoc] at h₁ ⊢
  rw [h₁, coconesToArrows, ← Category.assoc (lift _ _), comp_arrowsMk, arrowsMk_fst,
    MonoidalClosed.uncurry_curry]
  have h₂ : lift (𝟙 T) (SSet.const (coconePoint f)) =
      lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ≫
        (𝟙 T ⊗ₘ (SSet.const (coconePoint f) : (Δ[0] : SSet.{u}) ⟶ _)) := by
    rw [lift_map, Category.id_comp, SSet.comp_const]
  rw [h₂, comp_whiskerRight, Category.assoc, map_whiskerRight_cylinder, map_coconesCone,
    ← homEquiv_coconesHomEquiv, coconesHomEquiv_const_coconePoint, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  ext1 <;> simp

/-! ### Loops and edges -/

section Edges

variable {K E : SSet.{u}} (Ψ : T ⊗ K ⟶ E)

private def prodEdge {t t' : T _⦋0⦌} (τ : Edge t t') {p p' : K _⦋0⦌} (e : Edge p p') :
    Edge (X := T ⊗ K) (t, p) (t', p') :=
  Edge.mk (X := T ⊗ K) (τ.edge, e.edge) (Prod.ext τ.src_eq e.src_eq) (Prod.ext τ.tgt_eq e.tgt_eq)

/-- The image of a pair of edges. -/
private def pairEdge {t t' : T _⦋0⦌} (τ : Edge t t') {p p' : K _⦋0⦌} (e : Edge p p') :
    Edge (Ψ.app (op ⦋0⦌) (t, p)) (Ψ.app (op ⦋0⦌) (t', p')) :=
  (prodEdge τ e).map Ψ

private theorem homMk_pairEdge_comp {t₀ t₁ t₂ : T _⦋0⦌} {τ₀₁ : Edge t₀ t₁} {τ₁₂ : Edge t₁ t₂}
    {τ₀₂ : Edge t₀ t₂} (h : Edge.CompStruct τ₀₁ τ₁₂ τ₀₂) {p₀ p₁ p₂ : K _⦋0⦌} {e₀₁ : Edge p₀ p₁}
    {e₁₂ : Edge p₁ p₂} {e₀₂ : Edge p₀ p₂} (h' : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    homMk (pairEdge Ψ τ₀₁ e₀₁) ≫ homMk (pairEdge Ψ τ₁₂ e₁₂) = homMk (pairEdge Ψ τ₀₂ e₀₂) :=
  HomotopyCategory.homMk_comp_homMk ((Edge.CompStruct.mk (X := T ⊗ K) (e₀₁ := prodEdge τ₀₁ e₀₁)
    (e₁₂ := prodEdge τ₁₂ e₁₂) (e₀₂ := prodEdge τ₀₂ e₀₂) (h.simplex, h'.simplex)
    (Prod.ext h.d₂ h'.d₂) (Prod.ext h.d₀ h'.d₀) (Prod.ext h.d₁ h'.d₁)).map Ψ)

private theorem homMk_pairEdge_id (t : T _⦋0⦌) (p : K _⦋0⦌) :
    homMk (pairEdge Ψ (.id t) (.id p)) = 𝟙 _ := by
  rw [← HomotopyCategory.homMk_id]
  exact congrArg homMk (Edge.ext (congrArg Edge.edge (Edge.map_id (X := T ⊗ K) (t, p) Ψ)))

private theorem homMk_pairEdge_square {t t' : T _⦋0⦌} (τ : Edge t t') {p p' : K _⦋0⦌}
    (e : Edge p p') :
    homMk (pairEdge Ψ (.id t) e) ≫ homMk (pairEdge Ψ τ (.id p')) =
      homMk (pairEdge Ψ τ (.id p)) ≫ homMk (pairEdge Ψ (.id t') e) :=
  (homMk_pairEdge_comp Ψ (.idComp τ) (.compId e)).trans
    (homMk_pairEdge_comp Ψ (.compId τ) (.idComp e)).symm

private theorem homMk_pairEdge_congr [K.Quasicategory] (t : T _⦋0⦌) {p p' : K _⦋0⦌}
    {e e' : Edge p p'} (h : homMk e = homMk e') :
    homMk (pairEdge Ψ (.id t) e) = homMk (pairEdge Ψ (.id t) e') := by
  obtain ⟨c⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk e ≫ homMk (.id p') = homMk e' by
      rw [HomotopyCategory.homMk_id, Category.comp_id, h])
  rw [← homMk_pairEdge_comp Ψ (.idComp (.id t)) c, homMk_pairEdge_id, Category.comp_id]

end Edges

/-! ### The action on the slice -/

section Slice

private theorem homMk_comp_eq_of_edges {E : SSet.{u}} {a b c a' a₁ b₁ c₁ a₁' : E _⦋0⦌}
    {f : Edge a b} {g : Edge b c} {f' : Edge a a'} {g' : Edge a' c}
    {f₁ : Edge a₁ b₁} {g₁ : Edge b₁ c₁} {f₁' : Edge a₁ a₁'} {g₁' : Edge a₁' c₁}
    (h : homMk f ≫ homMk g = homMk f' ≫ homMk g') (hf : f₁.edge = f.edge) (hg : g₁.edge = g.edge)
    (hf' : f₁'.edge = f'.edge) (hg' : g₁'.edge = g'.edge) :
    homMk f₁ ≫ homMk g₁ = homMk f₁' ≫ homMk g₁' := by
  obtain rfl : a₁ = a := by rw [← f₁.src_eq, hf, f.src_eq]
  obtain rfl : b₁ = b := by rw [← f₁.tgt_eq, hf, f.tgt_eq]
  obtain rfl : c₁ = c := by rw [← g₁.tgt_eq, hg, g.tgt_eq]
  obtain rfl : a₁' = a' := by rw [← f₁'.tgt_eq, hf', f'.tgt_eq]
  rwa [Edge.ext hf, Edge.ext hg, Edge.ext hf', Edge.ext hg']

private theorem homMk_ofEq_congr {E : SSet.{u}} {a b a' b' : E _⦋0⦌} {e e' : Edge a b}
    (h : homMk e = homMk e') (ha : a = a') (hb : b = b') :
    homMk (e.ofEq ha hb) = homMk (e'.ofEq ha hb) := by
  subst ha hb
  exact h

variable (x) in
/-- The comparison of the slice with the space of arrows to `x`. -/
private abbrev sliceToArrows : constSlice x Δ[0] ⟶ arrowsTo x :=
  overcategoryToFixedTargetArrowFiber _

private instance [C.Quasicategory] : (mapHomotopyCategory (sliceToArrows x)).IsEquivalence :=
  (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber
      _)).isEquivalence_mapHomotopyCategory

private abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private theorem pt_eq (v : (Δ[0] : SSet.{u}) _⦋0⦌) : v = pt :=
  stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)

private theorem const_app_pt {X : SSet.{u}} (y : X _⦋0⦌) :
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌) pt = y :=
  (congrArg ((SSet.const y : (Δ[0] : SSet.{u}) ⟶ X).app (op ⦋0⦌))
    (pt_eq (stdSimplex.objEquiv.symm (𝟙 _))).symm).trans (SSet.yonedaEquiv_const y)

private theorem coconesToArrows_pt (d : (constSlice x Δ[0]) _⦋0⦌) :
    (coconesToArrows (x := x) (SSet.yonedaEquiv.symm d ≫ simplicialOvercategoryProjection _)).app
      (op ⦋0⦌) (pt, sliceObjectPoint d) = (sliceToArrows x).app (op ⦋0⦌) d := by
  have h := ConcreteCategory.congr_hom (congr_app
    (lift_coconePoint_coconesToArrows (SSet.yonedaEquiv.symm d)) (op ⦋0⦌)) pt
  refine Eq.trans ?_ (h.trans ?_)
  · exact congrArg (fun y ↦ (coconesToArrows (x := x) _).app (op ⦋0⦌) (pt, y))
      (const_app_pt (sliceObjectPoint d)).symm
  · refine congrArg ((sliceToArrows x).app (op ⦋0⦌)) ?_
    rw [SSet.yonedaEquiv_symm_zero]
    exact const_app_pt d

/-- The endomorphism of `d` in the space of arrows given by a loop in the space of morphisms. -/
private def loopArrow (d : (constSlice x Δ[0]) _⦋0⦌)
    (e : Edge (sliceObjectPoint d) (sliceObjectPoint d)) :
    Edge ((sliceToArrows x).app (op ⦋0⦌) d) ((sliceToArrows x).app (op ⦋0⦌) d) :=
  (pairEdge (coconesToArrows _) (.id pt) e).ofEq (coconesToArrows_pt d) (coconesToArrows_pt d)

variable [C.Quasicategory]

/-- The action of the fundamental group of the space of morphisms from the source of `d` to `x`, at
the structure map of `d`, on the object `d` of the slice: a loop of arrows with constant source is
an endomorphism of `d`. -/
def sliceObjectLoop
    (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (a : SimplicialHomotopyGroup (sliceObjectMaps d) 1 (sliceObjectPoint d)) :
    HomotopyCategory.mk d ⟶ HomotopyCategory.mk d :=
  (mapHomotopyCategory (sliceToArrows x)).preimage
    (homMk (loopArrow d (SimplicialHomotopyGroup.loopEdge a.mk_surjective.choose)))

private theorem map_sliceObjectLoop (d : (constSlice x Δ[0]) _⦋0⦌)
    (p : (sliceObjectMaps d).PtSimplex 1 (sliceObjectPoint d)) :
    (mapHomotopyCategory (sliceToArrows x)).map (sliceObjectLoop d (.mk p)) =
      homMk (loopArrow d (SimplicialHomotopyGroup.loopEdge p)) := by
  have key {p q : (sliceObjectMaps d).PtSimplex 1 (sliceObjectPoint d)}
      (h : SimplicialHomotopyGroup.mk p = SimplicialHomotopyGroup.mk q) :
      homMk (loopArrow d (SimplicialHomotopyGroup.loopEdge p)) =
        homMk (loopArrow d (SimplicialHomotopyGroup.loopEdge q)) := by
    have h' := congrArg SimplicialHomotopyGroup.loopHom h
    rw [SimplicialHomotopyGroup.loopHom_mk, SimplicialHomotopyGroup.loopHom_mk] at h'
    exact homMk_ofEq_congr (homMk_pairEdge_congr (coconesToArrows _) pt h') _ _
  exact (Functor.map_preimage _ _).trans
    (key (SimplicialHomotopyGroup.mk_surjective (.mk p)).choose_spec)

private theorem homMk_eq_id_of_edge {E : SSet.{u}} {a : E _⦋0⦌} (e : Edge a a) {v : E _⦋0⦌}
    (h : e.edge = E.σ 0 v) : homMk e = 𝟙 _ := by
  obtain rfl : v = a := by rw [← (Edge.id v).src_eq, ← e.src_eq, h]; rfl
  rw [← HomotopyCategory.homMk_id]
  exact congrArg homMk (Edge.ext h)

private theorem homMk_ofEq_comp {E : SSet.{u}} {a a' : E _⦋0⦌} {e f g : Edge a a}
    (h : homMk e ≫ homMk f = homMk g) (ha : a = a') :
    homMk (e.ofEq ha ha) ≫ homMk (f.ofEq ha ha) = homMk (g.ofEq ha ha) := by
  subst ha
  exact h

variable (d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)

/-- The action takes products to compositions. -/
theorem sliceObjectLoop_mul
    (a b : SimplicialHomotopyGroup (sliceObjectMaps d) 1 (sliceObjectPoint d)) :
    sliceObjectLoop d (a * b) = sliceObjectLoop d a ≫ sliceObjectLoop d b := by
  obtain ⟨p, rfl⟩ := a.mk_surjective
  obtain ⟨q, rfl⟩ := b.mk_surjective
  apply (mapHomotopyCategory (sliceToArrows x)).map_injective
  rw [Functor.map_comp, SimplicialHomotopyGroup.mk_mul_mk]
  refine (map_sliceObjectLoop d _).trans (Eq.trans ?_ (congrArg₂ (· ≫ ·)
    (map_sliceObjectLoop d p) (map_sliceObjectLoop d q)).symm)
  exact (homMk_ofEq_comp (homMk_pairEdge_comp _ (.idComp (.id pt))
    (SimplicialHomotopyGroup.loopCompStruct (SimplicialHomotopyGroup.mulStruct p q 0))) _).symm

/-- The trivial loop acts by the identity. -/
theorem sliceObjectLoop_one : sliceObjectLoop d 1 = 𝟙 _ := by
  apply (mapHomotopyCategory (sliceToArrows x)).map_injective
  refine Eq.trans ?_ ((mapHomotopyCategory (sliceToArrows x)).map_id _).symm
  refine (map_sliceObjectLoop d .const).trans ?_
  have key {E : SSet.{u}} {a a' : E _⦋0⦌} {e : Edge a a} (h : homMk e = 𝟙 _) (ha : a = a') :
      homMk (e.ofEq ha ha) = 𝟙 _ := by
    subst ha
    exact h
  refine key ?_ _
  refine (homMk_pairEdge_congr (coconesToArrows _) pt ?_).trans (homMk_pairEdge_id _ _ _)
  rw [HomotopyCategory.homMk_id]
  exact SimplicialHomotopyGroup.homMk_loopEdge_const

private theorem map_eq_id_of_comp {Z E D : SSet.{u}} [Z.Quasicategory] {J : Z ⟶ E} {q : E ⟶ D}
    {r : Z ⟶ D} (h : J ≫ q = r) {z : Z _⦋0⦌} (f : HomotopyCategory.mk z ⟶ .mk z)
    (hf : (mapHomotopyCategory q).map ((mapHomotopyCategory J).map f) = 𝟙 _) :
    (mapHomotopyCategory r).map f = 𝟙 _ := by
  subst h
  obtain ⟨e, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
  exact hf

omit [C.Quasicategory] in
private theorem homMk_loopArrow_source (e : Edge (sliceObjectPoint d) (sliceObjectPoint d)) :
    homMk ((loopArrow d e).map (pullback.fst (arrowEndpoint C 1) _ ≫ arrowEndpoint C 0)) = 𝟙 _ := by
  let a : (Δ[0] : SSet.{u}) ⟶ C := SSet.yonedaEquiv.symm d ≫ simplicialOvercategoryProjection _
  refine homMk_eq_id_of_edge _ (v := a.app (op ⦋0⦌) pt) ?_
  let z : ((Δ[0] : SSet.{u}) ⊗ sliceObjectMaps d : SSet.{u}) _⦋1⦌ :=
    ((Δ[0] : SSet.{u}).σ 0 pt, e.edge)
  have h := ConcreteCategory.congr_hom (congr_app (coconesToArrows_source (x := x) a) (op ⦋1⦌)) z
  exact h.trans (SSet.σ_naturality_apply a _ _)

/-- The action of a loop is the identity on the source of `d`. -/
theorem map_projection_sliceObjectLoop
    (a : SimplicialHomotopyGroup (sliceObjectMaps d) 1 (sliceObjectPoint d)) :
    (mapHomotopyCategory (simplicialOvercategoryProjection _)).map (sliceObjectLoop d a) = 𝟙 _ := by
  obtain ⟨p, rfl⟩ := a.mk_surjective
  refine map_eq_id_of_comp (overcategoryToFixedTargetArrowFiber_source _) _ ?_
  rw [map_sliceObjectLoop]
  exact homMk_loopArrow_source d _

/-- The edge of `Δ[1]`. -/
private def unitEdge : Edge ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌) (pt.{u}))
    ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌) (pt.{u})) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
      exact congrArg ((stdSimplex.δ (1 : Fin 2)).app (op ⦋0⦌)) (pt_eq _))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, Category.comp_id]
      exact congrArg ((stdSimplex.δ (0 : Fin 2)).app (op ⦋0⦌)) (pt_eq _))

variable {d} {d' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}

omit [C.Quasicategory] in
private theorem loopArrow_edge_restrict (f : Edge d' d) {d₁ : (constSlice x Δ[0]) _⦋0⦌}
    (k : (Δ[0] : SSet.{u}) ⟶ Δ[1]) (h : k ≫ SSet.yonedaEquiv.symm f.edge ≫
      simplicialOvercategoryProjection _ = SSet.yonedaEquiv.symm d₁ ≫
        simplicialOvercategoryProjection _)
    (e : Edge (sliceEdgePoint f) (sliceEdgePoint f))
    (e₁ : Edge (sliceObjectPoint d₁) (sliceObjectPoint d₁))
    (he : e₁.edge = (coconesRestrict (x := x) k h).app (op ⦋1⦌) e.edge) :
    (loopArrow d₁ e₁).edge =
      (pairEdge (coconesToArrows (x := x) _) (.id (k.app (op ⦋0⦌) pt)) e).edge := by
  let z : ((Δ[0] : SSet.{u}) ⊗ sliceEdgeMaps f : SSet.{u}) _⦋1⦌ :=
    ((Δ[0] : SSet.{u}).σ 0 pt, e.edge)
  have h₁ := ConcreteCategory.congr_hom (congr_app (whiskerRight_coconesToArrows (x := x) k h)
    (op ⦋1⦌)) z
  refine Eq.trans ?_ (h₁.symm.trans ?_)
  · exact congrArg (fun y ↦ (coconesToArrows (x := x) _).app (op ⦋1⦌)
      ((Δ[0] : SSet.{u}).σ 0 pt, y)) he
  · exact congrArg (fun y ↦ (coconesToArrows (x := x) _).app (op ⦋1⦌) (y, e.edge))
      (SSet.σ_naturality_apply _ _ _)

omit [C.Quasicategory] in
private theorem sliceToArrows_edge (f : Edge d' d) :
    (f.map (sliceToArrows x)).edge = (pairEdge (coconesToArrows (x := x)
      (SSet.yonedaEquiv.symm f.edge ≫ simplicialOvercategoryProjection _)) unitEdge
        (.id (sliceEdgePoint f))).edge := by
  have h := ConcreteCategory.congr_hom (congr_app
    (lift_coconePoint_coconesToArrows (SSet.yonedaEquiv.symm f.edge)) (op ⦋1⦌))
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  refine Eq.trans ?_ (h.symm.trans ?_)
  · have h₁ : (SSet.yonedaEquiv.symm f.edge).app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 Δ[1])) = f.edge :=
      SSet.yonedaEquiv_symm_app_id f.edge
    exact congrArg ((sliceToArrows x).app (op ⦋1⦌)) h₁.symm
  · exact congrArg (fun y ↦ (coconesToArrows (x := x) _).app (op ⦋1⦌)
      (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), y)) (SimplicialHomotopyGroup.yonedaEquiv_const_edge
        (x := sliceEdgePoint f))

private theorem sliceObjectLoop_comp_aux (f : Edge d' d)
    (p : (sliceEdgeMaps f).PtSimplex 1 (sliceEdgePoint f)) :
    sliceObjectLoop d' (.map (sliceEdgeSrc f) _ (sliceEdgeSrc_point f) (.mk p)) ≫ homMk f =
      homMk f ≫ sliceObjectLoop d (.map (sliceEdgeTgt f) _ (sliceEdgeTgt_point f) (.mk p)) := by
  apply (mapHomotopyCategory (sliceToArrows x)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  refine (congrArg (· ≫ _) (map_sliceObjectLoop d' _)).trans
    (Eq.trans ?_ (congrArg (_ ≫ ·) (map_sliceObjectLoop d _)).symm)
  refine homMk_comp_eq_of_edges (homMk_pairEdge_square (coconesToArrows (x := x)
    (SSet.yonedaEquiv.symm f.edge ≫ simplicialOvercategoryProjection _)) unitEdge
      (SimplicialHomotopyGroup.loopEdge p)) ?_ (sliceToArrows_edge f) (sliceToArrows_edge f) ?_
  · exact loopArrow_edge_restrict f _ (edge_src f) _ _ rfl
  · exact loopArrow_edge_restrict f _ (edge_tgt f) _ _ rfl

/-- **Naturality of the action.** For a morphism `f : d' ⟶ d` of the slice, the map of spaces of
morphisms given by precomposition with `f` is compatible with the maps to the evaluations of the
cotensors and with the actions of the loops. -/
theorem exists_sliceObjectLoop_comp (f : Edge d' d) :
    ∃ (φ : sliceObjectMaps d ⟶ sliceObjectMaps d')
      (hφ : φ.app (op ⦋0⦌) (sliceObjectPoint d) = sliceObjectPoint d'),
      (∀ {n : ℕ} {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
        (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
        (a : SimplicialHomotopyGroup (sliceObjectMaps d) n (sliceObjectPoint d)),
        homMk f ≫ sphereEvaluationHom d hq hlim a =
          sphereEvaluationHom d' hq hlim (SimplicialHomotopyGroup.map φ _ hφ a)) ∧
      ∀ a : SimplicialHomotopyGroup (sliceObjectMaps d) 1 (sliceObjectPoint d),
        sliceObjectLoop d' (SimplicialHomotopyGroup.map φ _ hφ a) ≫ homMk f =
          homMk f ≫ sliceObjectLoop d a := by
  obtain ⟨s, hs, hs'⟩ := exists_section_sliceEdgeTgt f
  refine ⟨s ≫ sliceEdgeSrc f, (congrArg ((sliceEdgeSrc f).app (op ⦋0⦌)) hs').trans
    (sliceEdgeSrc_point f), fun hq hlim a ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨g, hg, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
    rw [SimplicialHomotopyGroup.map_sphereClass, sphereEvaluationHom_apply,
      sphereEvaluationHom_apply, ← Category.assoc]
    exact congrArg (· ≫ eqToHom _) (homMk_comp_evaluationClass _ f (G := g ≫ s)
      ((congrArg (s.app (op ⦋0⦌)) hg).trans hs') (by rw [Category.assoc, hs, Category.comp_id])
        (Category.assoc _ _ _) _ _)
  · obtain ⟨p, hp⟩ := (SimplicialHomotopyGroup.map s _ hs' a).mk_surjective
    have h := sliceObjectLoop_comp_aux f p
    rw [hp, ← SimplicialHomotopyGroup.map_comp, ← SimplicialHomotopyGroup.map_comp] at h
    refine h.trans (congrArg (homMk f ≫ sliceObjectLoop d ·) ?_)
    have key {φ : sliceObjectMaps d ⟶ sliceObjectMaps d} (h : φ = 𝟙 _)
        (h' : φ.app (op ⦋0⦌) (sliceObjectPoint d) = sliceObjectPoint d) :
        SimplicialHomotopyGroup.map φ _ h' a = a := by
      subst h
      exact SimplicialHomotopyGroup.map_id a
    exact key hs _

end Slice

end

end HigherToposTheory
