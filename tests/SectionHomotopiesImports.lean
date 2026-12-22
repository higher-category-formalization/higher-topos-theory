module

import HigherToposTheory.Chapter2.SectionHomotopies

open HigherToposTheory

example : List Lean.Name :=
  [``isLeftAnodyne_of_section_fixedHomotopy,
    ``isRightAnodyne_of_section_fixedHomotopy,
    ``exists_fiberwiseHomotopy_section_not_leftAnodyne,
    ``exists_fiberwiseHomotopy_section_not_rightAnodyne]
