module

public import HigherToposTheory.Chapter5.CorepresentingTower
import all HigherToposTheory.Chapter5.CorepresentingTower
public import HigherToposTheory.Chapter5.CompatibleKanTowerReplacement
public import HigherToposTheory.Chapter5.FilteredDiagramLimitComparison
public import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter5.CompactCardinalBounds
import all HigherToposTheory.Chapter5.DiagramCorepresentingCones
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

public section

open CategoryTheory Limits Opposite HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

open CorepresentingStages CompactDiagramComparison

variable {J : Type u} [PartialOrder J]

private def stageKanCones {T : SSet.{u}} (r : CategoryTheory.nerve J ⟶ T) :
    Over T ⥤ (WithTerminal J ⥤ SSet.{u}) where
  obj E := strictKanCone r E
  map f := Functor.whiskerRight (strictConeMap r f) filteredColimitKanReplacement
  map_id E := by
    have h : strictConeMap r (𝟙 E) = 𝟙 _ := by
      ext j : 2
      apply pullback.hom_ext
      · simp [strictConeMap]
      · simp [strictConeMap]
    rw [h]
    ext j : 2
    exact filteredColimitKanReplacement.map_id _
  map_comp f g := by
    rw [strictConeMap_comp, Functor.whiskerRight_comp]

private theorem corepresentingPoint_kan {C : SSet.{u}} [C.Quasicategory]
    (x y : (Δ[0] : SSet.{u}) ⟶ C) : (corepresentingLeftFibration x y).left.KanComplex :=
  kanComplex_simplicialUndercategoryFiber x y

private theorem corepresentingPoint_fibration {C D : SSet.{u}} [D.Quasicategory]
    (f : C ⟶ D) [InnerFibration f]
    {x y : (Δ[0] : SSet.{u}) ⟶ C} {x' y' : (Δ[0] : SSet.{u}) ⟶ D}
    (hx : x ≫ f = x') (hy : y ≫ f = y') :
    Fibration (corepresentingLeftFibrationMap f hx hy).left := by
  subst x'
  subst y'
  let : (corepresentingLeftFibration (x ≫ f) (y ≫ f)).left.KanComplex := corepresentingPoint_kan _ _
  exact fibration_of_isLeftFibration_of_kanComplex _
    (isLeftFibration_corepresentingLeftFibrationMap f x y)

private theorem geometric_eqToHom {A B : SSet.{u}} (h : A = B) :
    simplicialGeometricWeakEquivalences (eqToHom h) := by
  subst B
  exact simplicialGeometricWeakEquivalences.id_mem _

private theorem geometricWeakEquivalence_of_kanTowerCone
    {A B : ℕᵒᵖ ⥤ SSet.{u}} {s : Cone A} {t : Cone B} (hs : IsLimit s) (ht : IsLimit t)
    (η : A ⟶ B) (w : s.pt ⟶ t.pt)
    (hw : ∀ n, w ≫ t.π.app n = s.π.app n ≫ η.app n)
    (hA : ∀ n : ℕ, (A.obj (op n)).KanComplex)
    (hB : ∀ n : ℕ, (B.obj (op n)).KanComplex)
    (ha : ∀ n : ℕ, Fibration (A.map (homOfLE (Nat.le_add_right n 1)).op))
    (hb : ∀ n : ℕ, Fibration (B.map (homOfLE (Nat.le_add_right n 1)).op))
    (hη : ∀ n : ℕ, simplicialGeometricWeakEquivalences (η.app (op n))) :
    simplicialGeometricWeakEquivalences w := by
  let a := (limit.isLimit A).conePointUniqueUpToIso hs
  let b := (limit.isLimit B).conePointUniqueUpToIso ht
  have hSq : limMap η ≫ b.hom = a.hom ≫ w := by
    apply ht.hom_ext
    intro n
    have ha' : a.hom ≫ s.π.app n = limit.π A n :=
      (limit.isLimit A).conePointUniqueUpToIso_hom_comp hs n
    have hb' : b.hom ≫ t.π.app n = limit.π B n :=
      (limit.isLimit B).conePointUniqueUpToIso_hom_comp ht n
    rw [Category.assoc, hb', limMap_π, Category.assoc, hw, ← Category.assoc, ha']
  have hHom : HasSimplicialHomotopyInverse (limMap η) :=
    hasSimplicialHomotopyInverse_limMap_of_kanTowers η hA hB ha hb (fun n ↦ by
      let : (A.obj (op n)).KanComplex := hA n
      let : (B.obj (op n)).KanComplex := hB n
      exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
        ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hη n)))
  have h := simplicialGeometricWeakEquivalences_of_homotopyInverse hHom
  have h' : simplicialGeometricWeakEquivalences (limMap η ≫ b.hom) :=
    (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso (limMap η) b.hom).2 h
  exact (simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso a.hom w).1
    ((congrArg (fun m ↦ simplicialGeometricWeakEquivalences m) hSq).mp h')

private abbrev corepresentingPointStageComparison {C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone (nerve J) ⟶ C)
    (j : WithTerminal J) (e : (Δ[0] : SSet.{u}) ⟶ C)
    (h : e = (stageVertex j ≫ ((stages (coneBase J)).obj j).hom) ≫ c) :
    (corepresentingLeftFibration x e).left ⟶
      (strictKanCone (coneBase J) (corepresentingLeftFibration x c)).obj j :=
  eqToHom (congrArg (fun k ↦ (corepresentingLeftFibration x k).left) h) ≫
    (fiberToStage ((stages (coneBase J)).obj j) (stageVertex j) x c ≫
      filteredColimitKanReplacementUnit.app _)

private theorem corepresentingPointStageComparison_naturality {C D : SSet.{u}}
    (f : C ⟶ D) {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : simplicialRightCone (nerve J) ⟶ C} {d : simplicialRightCone (nerve J) ⟶ D}
    (hx : x ≫ f = y) (hc : c ≫ f = d)
    (j : WithTerminal J)
    (g : (Δ[0] : SSet.{u}) ⟶ C) (h : (Δ[0] : SSet.{u}) ⟶ D)
    (hg : g = (stageVertex j ≫ ((stages (coneBase J)).obj j).hom) ≫ c)
    (hh : h = (stageVertex j ≫ ((stages (coneBase J)).obj j).hom) ≫ d)
    (hgh : g ≫ f = h) :
    (corepresentingLeftFibrationMap f hx hgh).left ≫ corepresentingPointStageComparison y d j h hh =
      corepresentingPointStageComparison x c j g hg ≫
        ((stageKanCones (coneBase J)).map (corepresentingLeftFibrationMap f hx hc)).app j := by
  subst g
  subst h
  let U := (stages (coneBase J)).obj j
  let v := stageVertex j
  let a₁ := fiberToStage U v x c
  let a₂ := fiberToStage U v y d
  let m₁ := stageMap U (corepresentingLeftFibrationMap f hx hc)
  let m₂ := (corepresentingLeftFibrationMap f hx hgh).left
  let α := filteredColimitKanReplacementUnit.app (stageTotal U (corepresentingLeftFibration x c))
  let β := filteredColimitKanReplacementUnit.app (stageTotal U (corepresentingLeftFibration y d))
  have hw : m₂ ≫ a₂ = a₁ ≫ m₁ := fiberToStage_naturality U v f hx hc
  have he : m₂ ≫ (𝟙 _ ≫ a₂ ≫ β) = (𝟙 _ ≫ a₁ ≫ α) ≫ filteredColimitKanReplacement.map m₁ := by
    simp only [Category.id_comp]
    calc
      _ = (m₂ ≫ a₂) ≫ β := (Category.assoc _ _ _).symm
      _ = (a₁ ≫ m₁) ≫ β := congrArg (· ≫ β) hw
      _ = a₁ ≫ m₁ ≫ β := Category.assoc _ _ _
      _ = a₁ ≫ α ≫ filteredColimitKanReplacement.map m₁ :=
        congrArg (a₁ ≫ ·) (filteredColimitKanReplacementUnit.naturality m₁)
      _ = _ := (Category.assoc _ _ _).symm
  exact he

private def corepresentingPointTowerToStage {F : ℕᵒᵖ ⥤ SSet.{u}} (d : Cone F)
    (x : (Δ[0] : SSet.{u}) ⟶ d.pt) (c : simplicialRightCone (CategoryTheory.nerve J) ⟶ d.pt)
    (j : WithTerminal J) :
    corepresentingTower d x ((stageVertex j ≫ ((stages (coneBase J)).obj j).hom) ≫ c) ⋙
      Over.forget Δ[0] ⟶ corepresentingTower d x c ⋙ stageKanCones (coneBase J) ⋙
        (evaluation _ _).obj j where
  app n := corepresentingPointStageComparison (x ≫ d.π.app n) (c ≫ d.π.app n) j _
    (Category.assoc _ _ _)
  naturality m n f := by
    let u := stageVertex j ≫ ((stages (coneBase J)).obj j).hom
    have hx : (x ≫ d.π.app m) ≫ F.map f = x ≫ d.π.app n :=
      (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (d.w f))
    have hc : (c ≫ d.π.app m) ≫ F.map f = c ≫ d.π.app n :=
      (Category.assoc _ _ _).trans (congrArg (c ≫ ·) (d.w f))
    have hp : ((u ≫ c) ≫ d.π.app m) ≫ F.map f = (u ≫ c) ≫ d.π.app n :=
      (Category.assoc _ _ _).trans (congrArg ((u ≫ c) ≫ ·) (d.w f))
    exact corepresentingPointStageComparison_naturality (F.map f) hx hc j _ _
      (Category.assoc _ _ _) (Category.assoc _ _ _) hp

/-- The original corepresenting comparison on a strict limit cone of
quasicategories is a weak equivalence if it is so at the stages of a
fibrational tower. The base is a cardinal-filtered poset. -/
theorem geometric_corepresentingTower_of_poset {F : ℕᵒᵖ ⥤ SSet.{u}}
    (d : Cone F) (hd : IsLimit d) [d.pt.Quasicategory]
    (hF : ∀ n : ℕ, (F.obj (op n)).Quasicategory)
    (hFib : ∀ n : ℕ, InnerFibration (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (x : (Δ[0] : SSet.{u}) ⟶ d.pt) (c : simplicialRightCone (CategoryTheory.nerve J) ⟶ d.pt)
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ] (hκ : Cardinal.aleph0 < κ)
    (h : ∀ n : ℕ, simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ d.π.app (op n)) (c ≫ d.π.app (op n))).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let : CategoryTheory.IsFiltered J := isFiltered_of_isCardinalFiltered J κ
  let r := coneBase J
  let E := corepresentingLeftFibration x c
  let Φ := stageKanCones r
  let D := corepresentingTower d x c
  let W := D ⋙ Φ
  have hW (n : ℕ) (j : WithTerminal J) : ((W.obj (op n)).obj j).KanComplex :=
    kanComplex_strictKanCone_obj r _ j
  obtain ⟨G, η, hG, hGfib, hη⟩ := exists_compatibleKanTowerReplacement W hW
  let B₀ : Cone W := Φ.mapCone (corepresentingTowerCone d x c)
  let B : Cone G := { pt := B₀.pt, π := B₀.π ≫ η }
  let a := limit.lift G B
  have ha (j : WithTerminal J) : simplicialGeometricWeakEquivalences (a.app j) := by
    let u := stageVertex j ≫ ((stages r).obj j).hom
    let V := corepresentingTower d x (u ≫ c) ⋙ Over.forget Δ[0]
    let ev := (evaluation (WithTerminal J) (SSet.{u})).obj j
    let L := (Over.forget Δ[0]).mapCone (corepresentingTowerCone d x (u ≫ c))
    let M := ev.mapCone (limit.cone G)
    have hL : IsLimit L := isLimit_corepresentingTowerCone_left d x _ hd
    have hM : IsLimit M := isLimitOfPreserves ev (limit.isLimit G)
    let α : V ⟶ G ⋙ ev :=
      corepresentingPointTowerToStage d x c j ≫ Functor.whiskerRight η ev
    let p := corepresentingPointStageComparison x c j (u ≫ c) rfl
    have hp : simplicialGeometricWeakEquivalences p :=
      simplicialGeometricWeakEquivalences.comp_mem _ _
        (geometric_eqToHom _)
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (fiberToStage_weak _ _ (stageVertex_cofinal j) x c) (kanUnit_weak _))
    have hSquare (n : ℕᵒᵖ) : (p ≫ a.app j) ≫ M.π.app n = L.π.app n ≫ α.app n := by
      have hLeg : a.app j ≫ (limit.π G n).app j = (B.π.app n).app j :=
        congrArg (fun m ↦ m.app j) (limit.lift_π B n)
      let q := corepresentingPointStageComparison (x ≫ d.π.app n) (c ≫ d.π.app n) j _
        (Category.assoc _ _ _)
      let l := (corepresentingLeftFibrationMap (d.π.app n) (x := x) (c := u ≫ c) rfl rfl).left
      let m := (Φ.map (corepresentingLeftFibrationMap (d.π.app n) (x := x) (c := c) rfl rfl)).app j
      have hLeg' : a.app j ≫ M.π.app n = m ≫ (η.app n).app j := hLeg
      have hNat : l ≫ q = p ≫ m :=
        corepresentingPointStageComparison_naturality (d.π.app n) rfl rfl j _ _
          rfl (Category.assoc _ _ _) rfl
      change (p ≫ a.app j) ≫ M.π.app n = l ≫ q ≫ (η.app n).app j
      calc
        _ = p ≫ a.app j ≫ M.π.app n := Category.assoc _ _ _
        _ = p ≫ m ≫ (η.app n).app j := congrArg (p ≫ ·) hLeg'
        _ = (p ≫ m) ≫ (η.app n).app j := (Category.assoc _ _ _).symm
        _ = (l ≫ q) ≫ (η.app n).app j := congrArg (· ≫ (η.app n).app j) hNat.symm
        _ = _ := Category.assoc _ _ _
    have hKanV (n : ℕ) : (V.obj (op n)).KanComplex := by
      let : (F.obj (op n)).Quasicategory := hF n
      exact corepresentingPoint_kan _ _
    have hFibV (n : ℕ) : Fibration (V.map (homOfLE (Nat.le_add_right n 1)).op) := by
      let : (F.obj (op n)).Quasicategory := hF n
      let f := F.map (homOfLE (Nat.le_add_right n 1)).op
      let : InnerFibration f := hFib n
      have hx : (x ≫ d.π.app (op (n + 1))) ≫ f = x ≫ d.π.app (op n) :=
        (Category.assoc _ _ _).trans (congrArg (x ≫ ·) (d.w (homOfLE (Nat.le_add_right n 1)).op))
      have hc : ((u ≫ c) ≫ d.π.app (op (n + 1))) ≫ f = (u ≫ c) ≫ d.π.app (op n) :=
        (Category.assoc _ _ _).trans (congrArg ((u ≫ c) ≫ ·)
          (d.w (homOfLE (Nat.le_add_right n 1)).op))
      exact corepresentingPoint_fibration f hx hc
    have hα (n : ℕ) : simplicialGeometricWeakEquivalences (α.app (op n)) := by
      let : (F.obj (op n)).Quasicategory := hF n
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (geometric_eqToHom _)
          (simplicialGeometricWeakEquivalences.comp_mem _ _
            (fiberToStage_weak _ _ (stageVertex_cofinal j) _ _) (kanUnit_weak _)))
        (hη n j)
    have hw := geometricWeakEquivalence_of_kanTowerCone hL hM α (p ≫ a.app j) hSquare hKanV
      (fun n ↦ hG n j) hFibV (fun n ↦ hGfib n j) hα
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms] at hp hw ⊢
    change IsIso (toKanHomotopyCategory.map p) at hp
    change IsIso (toKanHomotopyCategory.map (p ≫ a.app j)) at hw
    let : IsIso (toKanHomotopyCategory.map p) := hp
    have hComp : IsIso (toKanHomotopyCategory.map p ≫ toKanHomotopyCategory.map (a.app j)) :=
      (toKanHomotopyCategory.map_comp p (a.app j)) ▸ hw
    exact (isIso_comp_left_iff (toKanHomotopyCategory.map p) _).1 hComp
  apply (strictKanComparison_iff r E).1
  apply (withTerminalComparison_weakEquivalence_iff a ha).2
  apply withTerminalComparison_tower_weak (hasCardinalLT_natTowerArrows hκ) G hG hGfib
  intro n
  apply (withTerminalComparison_weakEquivalence_iff (η.app (op n)) (hη n)).1
  exact (strictKanComparison_iff r _).2 (h n)

/-- The original filtered cone comparison commutes with a fibrational
inverse tower of quasicategories for an uncountable regular cardinal. -/
theorem geometric_corepresentingTower {F : ℕᵒᵖ ⥤ SSet.{u}}
    (d : Cone F) (hd : IsLimit d) [d.pt.Quasicategory]
    (hF : ∀ n : ℕ, (F.obj (op n)).Quasicategory)
    (hFib : ∀ n : ℕ, InnerFibration (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (x : (Δ[0] : SSet.{u}) ⟶ d.pt) {K : SSet.{u}}
    (c : simplicialRightCone K ⟶ d.pt) {κ : Cardinal.{v}} (hK : IsKappaFiltered K κ)
    (hκ : Cardinal.aleph0 < κ)
    (h : ∀ n : ℕ, simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ d.π.app (op n)) (c ≫ d.π.app (op n))).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let τ : Cardinal.{u} := Order.succ Cardinal.aleph0
  have hτ : Cardinal.aleph0 < τ := Order.lt_succ _
  let : Fact τ.IsRegular := ⟨Cardinal.isRegular_succ le_rfl⟩
  obtain ⟨J, _, i, hJ, hi⟩ := exists_cofinal_filteredPoset (hK.at_firstUncountable hκ)
  let : IsCardinalFiltered J τ :=
    { nonempty_cocone := fun F hF ↦ by
        have hSize : HasCardinalLT (Set.range F.obj) τ :=
          (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
            (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
        obtain ⟨z, hz⟩ := hJ _ hSize
        exact ⟨{ pt := z, ι.app j := homOfLE (hz _ (Set.mem_range_self j)) }⟩ }
  let r := simplicialRightConeFunctor.map i
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  apply geometric_corepresentingTower_of_poset d hd hF hFib x (r ≫ c) hτ
  intro n
  let : (F.obj (op n)).Quasicategory := hF n
  exact (congrArg (fun e ↦ simplicialGeometricWeakEquivalences
    (corepresentingConeComparison (x ≫ d.π.app (op n)) e).left)
    (Category.assoc r c (d.π.app (op n)))).mpr
    ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 (h n))

end

end HigherToposTheory
